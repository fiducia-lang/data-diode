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
    return {k: 0 for k in FIELDS} | {"messages": 0}


def add(acc, u):
    for k in FIELDS:
        acc[k] += u.get(k, 0) or 0
    acc["messages"] += 1


def fmt(n):
    return f"{n:,}"


def print_row(label, acc, w):
    cells = [fmt(acc[k]) for k in FIELDS]
    billable = acc["input_tokens"] + acc["cache_creation_input_tokens"] + acc["cache_read_input_tokens"]
    print(f"{label:<{w}} {acc['messages']:>6} "
          + " ".join(f"{c:>13}" for c in cells)
          + f" {fmt(billable):>15}")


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
    ap.add_argument("--path", help="restrict --by-commit to commits touching this path")
    ap.add_argument("--since", help="ISO timestamp lower bound (inclusive)")
    ap.add_argument("--until", help="ISO timestamp upper bound (inclusive)")
    args = ap.parse_args()

    files = pick_files(args)
    total = zero()
    by_branch = defaultdict(zero)
    span = [None, None]

    # for --by-commit: collect (epoch, usage), bucket after the pass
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
        add(total, u)
        if args.by_branch:
            add(by_branch[d.get("gitBranch") or "(none)"], u)
        if args.by_commit and ts:
            timed.append((iso_to_epoch(ts), u))

    if args.by_commit:
        timed.sort()
        labels = [s[:48] for _, s in bounds] + ["(after last commit)"]
        edges = [e for e, _ in bounds] + [float("inf")]
        buckets = [zero() for _ in edges]
        prev = 0.0
        for i, edge in enumerate(edges):
            for ep, u in timed:
                if prev < ep <= edge:
                    add(buckets[i], u)
            prev = edge
        w = max([24] + [len(l) for l in labels])
        header = (f"{'work leading to commit':<{w}} {'msgs':>6} "
                  + " ".join(f"{SHORT[k]:>13}" for k in FIELDS)
                  + f" {'billable_in':>15}")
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
    header = (f"{'bucket':<{w}} {'msgs':>6} "
              + " ".join(f"{SHORT[k]:>13}" for k in FIELDS)
              + f" {'billable_in':>15}")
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
