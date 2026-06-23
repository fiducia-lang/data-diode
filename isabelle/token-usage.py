#!/usr/bin/env python3
"""Aggregate Claude Code token usage from session transcripts.

Claude Code persists every assistant turn (with its `usage` block and a
timestamp) to a JSONL transcript under
`~/.claude/projects/<url-encoded-cwd>/<session-id>.jsonl`. The live agent has
no token counter, but these logs do — so per-task / per-theory cost is
recoverable after the fact, which is what experience-report section 6.1 needs.

Usage:
    # whole newest transcript for this repo
    python3 isabelle/token-usage.py

    # break the session down by git branch (theories were built per-branch)
    python3 isabelle/token-usage.py --by-branch

    # delta for one task: record a timestamp before, then filter after
    python3 isabelle/token-usage.py --since 2026-06-23T13:00:00

    # a specific transcript / all transcripts
    python3 isabelle/token-usage.py --file ~/.claude/projects/.../sess.jsonl
    python3 isabelle/token-usage.py --all

Before/after a task: note `date -u +%FT%TZ` at the start, run with --since that
value at the end. (Cache TTL means cache_read dominates the input columns; the
'output' column is the closest proxy for work generated.)
"""
import argparse, glob, json, os, subprocess, sys
from collections import defaultdict
from datetime import datetime

FIELDS = ("input_tokens", "cache_creation_input_tokens",
          "cache_read_input_tokens", "output_tokens")
SHORT = {"input_tokens": "input", "cache_creation_input_tokens": "cache_w",
         "cache_read_input_tokens": "cache_r", "output_tokens": "output"}

# Pricing, USD per million tokens (claude.com/pricing). Cache writes split
# 5-minute (1.25x input) vs 1-hour (2x input); the transcript records the split
# under usage.cache_creation. Costs are computed PER MODEL, because this project
# was generated partly by Fable 5 (when available) and the rest by Opus 4.8.
#
# Opus 4.x rates are standard tier. NOTE: if the 1M-context tier carries a
# long-context premium above 200k tokens, the true Opus cost is higher (most
# turns ran with a large context).
#
# !! Fable 5 rates below are UNVERIFIED placeholders (set equal to Opus). Edit
#    them if you have the real card; the Fable slice is small (~12% of output,
#    ~4% of cache-read here) so the total is not very sensitive to them.
_OPUS = {"input": 15.0, "cache_w_5m": 18.75, "cache_w_1h": 30.0,
         "cache_r": 1.50, "output": 75.0}
RATES_BY_MODEL = {
    "claude-opus-4-8": _OPUS,
    "claude-fable-5":  dict(_OPUS),   # <-- UNVERIFIED placeholder; edit
    "_default":        _OPUS,
}


def cost_usd(acc):
    """Sum cost over the per-model token breakdown stored in `acc`."""
    total = 0.0
    for mdl, m in acc["models"].items():
        r = RATES_BY_MODEL.get(mdl, RATES_BY_MODEL["_default"])
        total += (m["in"] * r["input"] + m["cw5m"] * r["cache_w_5m"]
                  + m["cw1h"] * r["cache_w_1h"] + m["cr"] * r["cache_r"]
                  + m["out"] * r["output"])
    return total / 1_000_000


def transcript_dir(cwd):
    """Map a working directory to its Claude Code transcript directory."""
    enc = cwd.replace("/", "-")
    return os.path.expanduser(f"~/.claude/projects/{enc}")


def pick_files(args):
    if args.file:
        return [os.path.expanduser(args.file)]
    d = transcript_dir(args.cwd)
    files = sorted(glob.glob(os.path.join(d, "*.jsonl")), key=os.path.getmtime)
    if not files:
        sys.exit(f"no transcripts found in {d}")
    return files if args.all else [files[-1]]


def iter_assistant(files):
    for f in files:
        with open(f) as fh:
            for line in fh:
                try:
                    d = json.loads(line)
                except json.JSONDecodeError:
                    continue
                if d.get("type") != "assistant":
                    continue
                u = d.get("message", {}).get("usage")
                if isinstance(u, dict):
                    yield d, u


def iso_to_epoch(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00")).timestamp()


def commit_bounds(path):
    """(epoch, subject) per commit touching `path`, oldest first, in true UTC.

    `--date=unix` is timezone-independent, so it lines up with the transcript's
    UTC timestamps regardless of the committer's local clock."""
    fmt = "--format=%cd|%s"
    args = ["git", "log", "--reverse", "--date=unix", fmt]
    if path:
        args += ["--", path]
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout
    bounds = []
    for line in out.splitlines():
        ep, _, subj = line.partition("|")
        bounds.append((float(ep), subj))
    return bounds


def zero():
    return {k: 0 for k in FIELDS} | {"messages": 0, "cw_5m": 0, "cw_1h": 0,
                                     "models": {}}


def add(acc, u, model="?"):
    for k in FIELDS:
        acc[k] += u.get(k, 0) or 0
    cc = u.get("cache_creation") or {}
    cw5m = cc.get("ephemeral_5m_input_tokens", 0) or 0
    cw1h = cc.get("ephemeral_1h_input_tokens", 0) or 0
    acc["cw_5m"] += cw5m
    acc["cw_1h"] += cw1h
    acc["messages"] += 1
    m = acc["models"].setdefault(model, {"in": 0, "cw5m": 0, "cw1h": 0,
                                          "cr": 0, "out": 0})
    m["in"] += u.get("input_tokens", 0) or 0
    m["cw5m"] += cw5m
    m["cw1h"] += cw1h
    m["cr"] += u.get("cache_read_input_tokens", 0) or 0
    m["out"] += u.get("output_tokens", 0) or 0


def fmt(n):
    return f"{n:,}"


SHOW_COST = False


def header_line(w, label="bucket"):
    h = (f"{label:<{w}} {'msgs':>6} "
         + " ".join(f"{SHORT[k]:>13}" for k in FIELDS)
         + f" {'billable_in':>15}")
    return h + f" {'cost_usd':>10}" if SHOW_COST else h


def print_row(label, acc, w):
    cells = [fmt(acc[k]) for k in FIELDS]
    billable = acc["input_tokens"] + acc["cache_creation_input_tokens"] + acc["cache_read_input_tokens"]
    row = (f"{label:<{w}} {acc['messages']:>6} "
           + " ".join(f"{c:>13}" for c in cells)
           + f" {fmt(billable):>15}")
    if SHOW_COST:
        row += f" {'$' + format(cost_usd(acc), ',.2f'):>10}"
    print(row)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cwd", default=os.getcwd(),
                    help="repo whose transcripts to read (default: $PWD)")
    ap.add_argument("--file", help="a specific transcript .jsonl")
    ap.add_argument("--all", action="store_true",
                    help="aggregate all transcripts for the repo, not just newest")
    ap.add_argument("--by-branch", action="store_true",
                    help="break down by gitBranch")
    ap.add_argument("--by-commit", action="store_true",
                    help="break down by commit interval (work leading to each commit)")
    ap.add_argument("--by-model", action="store_true",
                    help="break down by model (opus-4-8 vs fable-5)")
    ap.add_argument("--path", help="restrict --by-commit to commits touching this path")
    ap.add_argument("--cost", action="store_true",
                    help="add an estimated USD cost column (per-model rates; see RATES_BY_MODEL)")
    ap.add_argument("--since", help="ISO timestamp lower bound (inclusive)")
    ap.add_argument("--until", help="ISO timestamp upper bound (inclusive)")
    args = ap.parse_args()

    global SHOW_COST
    SHOW_COST = args.cost

    files = pick_files(args)
    total = zero()
    by_branch = defaultdict(zero)
    by_model = defaultdict(zero)
    span = [None, None]

    # for --by-commit: collect (epoch, usage, model), bucket after the pass
    bounds = commit_bounds(args.path) if args.by_commit else []
    timed = []

    for d, u in iter_assistant(files):
        ts = d.get("timestamp")
        if args.since and (ts is None or ts < args.since):
            continue
        if args.until and (ts is None or ts > args.until):
            continue
        if ts:
            span[0] = ts if span[0] is None else min(span[0], ts)
            span[1] = ts if span[1] is None else max(span[1], ts)
        model = d.get("message", {}).get("model", "?")
        add(total, u, model)
        if args.by_branch:
            add(by_branch[d.get("gitBranch") or "(none)"], u, model)
        if args.by_model:
            add(by_model[model], u, model)
        if args.by_commit and ts:
            timed.append((iso_to_epoch(ts), u, model))

    if args.by_model:
        w = max([24] + [len(m) for m in by_model])
        header = header_line(w, "model")
        print(f"transcripts: {', '.join(os.path.basename(f) for f in files)}")
        if span[0]:
            print(f"time span:   {span[0]}  ..  {span[1]}")
        print(header)
        print("-" * len(header))
        for m in sorted(by_model, key=lambda k: -by_model[k]["output_tokens"]):
            print_row(m, by_model[m], w)
        print("-" * len(header))
        print_row("TOTAL", total, w)
        return

    if args.by_commit:
        timed.sort(key=lambda t: t[0])
        labels = [s[:48] for _, s in bounds] + ["(after last commit)"]
        edges = [e for e, _ in bounds] + [float("inf")]
        buckets = [zero() for _ in edges]
        prev = 0.0
        for i, edge in enumerate(edges):
            for ep, u, mdl in timed:
                if prev < ep <= edge:
                    add(buckets[i], u, mdl)
            prev = edge
        w = max([24] + [len(l) for l in labels])
        header = header_line(w, "work leading to commit")
        print(f"transcripts: {', '.join(os.path.basename(f) for f in files)}")
        if span[0]:
            print(f"time span:   {span[0]}  ..  {span[1]}")
        print("(commit-interval attribution: turns are bucketed by the commit\n"
              " they preceded; doc/refactor commits and long-session tails blur\n"
              " the split, and cache_r tracks context size, not work.)")
        print(header)
        print("-" * len(header))
        for lab, b in zip(labels, buckets):
            if b["messages"]:
                print_row(lab, b, w)
        print("-" * len(header))
        print_row("TOTAL", total, w)
        return

    w = max([24] + [len(b) for b in by_branch]) if args.by_branch else 24
    header = header_line(w)
    print(f"transcripts: {', '.join(os.path.basename(f) for f in files)}")
    if span[0]:
        print(f"time span:   {span[0]}  ..  {span[1]}")
    print(header)
    print("-" * len(header))
    if args.by_branch:
        for b in sorted(by_branch):
            print_row(b, by_branch[b], w)
        print("-" * len(header))
    print_row("TOTAL", total, w)


if __name__ == "__main__":
    main()
