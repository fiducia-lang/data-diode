# Constructing the data-diode Isabelle models — an experience report (draft notes)

Raw material for a future experience report. This is a reflective account of
*how* the six theories in this folder came to be: where we started, the pivots
that reshaped the work, where we landed, and — the part usually left out of
papers — what the human effort actually went into. Honest about the false
starts and the corrections, because those are the content of an experience
report.

> Status: working notes, written 2026-06. Numbers from the commit history of
> this folder and the `Statistics` section of [`Readme.md`](Readme.md).

---

## 1. Where we started

The task (issue #13) was, literally, to **build an Isabelle model and compare
it with the existing UPPAAL timed-automata model**. So the first theory,
[`DataDiode.thy`](DataDiode.thy), was built to *mirror the UPPAAL templates*:
an abstract inductive-trace model in Paulson's style, benign drivers following
a fixed protocol, a single-slot `pkt option` buffer. It proved the headline
secrecy/noninterference properties for all traces, cleanly, in ~100 lines of
proof. It looked finished.

That starting point turned out to be the wrong *altitude*, and recognising
that was the first and most important event in the project.

## 2. The pivots (each one a question from the domain expert)

The shape of the final development was set less by proof work than by a handful
of short questions, each of which redirected the effort from
plausible-but-shallow toward faithful-and-honest. Listed in order, because the
sequence *is* the experience:

1. **"Is your model from the C code and SDF directly?"**
   It was not — it mirrored UPPAAL, which mirrors an idealisation. This is the
   defining pivot. It produced [`DataDiodeImpl.thy`](DataDiodeImpl.thy): a
   from-the-sources model of `ddiode.c` + `datadiode.system`, with the drivers
   demoted to **untrusted adversaries** that may rewrite exactly their
   SDF-mapped regions. Modelling the real 1024-slot rings and the real flag
   protocol immediately surfaced **three findings the abstract/UPPAAL view
   hides** — most notably a 1-bit-per-slot *backpressure channel* from the
   inner side back to the outer side (Finding 2), and a skip-without-clear
   defect (Finding 3). The abstract model could not have found these; it had
   abstracted away the very state (per-slot occupancy) that carries the leak.

2. **"No rogue DMA writing outside mapped regions — is that true?"**
   I had silently assumed it. It is **false**: this system's SDF configures no
   SMMU, so a bus-mastering NIC can write anywhere. The honest response was
   [`DataDiodeDMA.thy`](DataDiodeDMA.thy), which drops the confinement
   assumption and proves confidentiality holds **iff** device DMA is confined
   by an IOMMU — with a concrete exfiltration run when it is not. An assumption
   I would have shipped as a footnote became a theorem with a visible
   hypothesis.

3. **"Non-termination is only true if you consider the scheduler — the C
   always terminates, doesn't it?"**
   Correct. The handler is run-to-completion; the drain loop always halts.
   [`DataDiodeLive.thy`](DataDiodeLive.thy) proves termination,
   deadlock-freedom and (fairness-conditional) progress, and the preemption /
   budget-and-period story was correctly relocated to being a *scheduler*
   property, not a property of the C.

4. **"The liveness operator doesn't seem to exist in Isabelle — is building
   such a library a huge task?"**
   Rather than hand-roll temporal operators, we restated the progress result in
   the mature **HOL-UNITY** library
   ([`unity/DataDiodeUNITY.thy`](unity/DataDiodeUNITY.thy)), getting `leadsTo`
   (◇) and `Always` (□) and the weak-fairness plumbing for free. The honest
   punchline (`env_not_stable_empty`) fell out: liveness holds for the diode
   alone but fails the moment the producer is also scheduled fairly.

5. **"It's unfortunate that `eth.c` stays out of scope."**
   This produced two things. First, the C1 trial
   ([`cparser/`](cparser/README.md)): actually running the seL4 C parser +
   AutoCorres on the diode loop, proving a property on the *tool-generated*
   model — and discovering that `eth.c` **cannot** be auto-formalised, not
   because it is complex but because parts of it (inline asm, MMIO, DMA) have
   *no C semantics* for any tool to translate. Second, much later,
   [`EthForward.thy`](EthForward.thy): modelling `eth.c`'s forwarding path by
   hand for an end-to-end **functional-correctness** property, as the
   raw-Isabelle baseline for the CoreFi comparison.

The recurring lesson: **the expert-in-the-loop corrections were the
highest-leverage, lowest-cost inputs in the whole project.** Each was one
sentence; each redirected days of would-be proof effort and, more importantly,
prevented shipping a confident-but-wrong claim.

## 3. Where we landed

Six theories, ~2,500 lines of proof, all checking in the `DataDiode` session in
~2 seconds (the UNITY theory adds a one-off `HOL-UNITY` image build):

| Theory | Lines | What it is |
|---|---|---|
| `DataDiode.thy` | 478 | abstract model, mirrors UPPAAL (the starting point) |
| `DataDiodeImpl.thy` | 891 | implementation-faithful, untrusted drivers — the findings live here |
| `DataDiodeDMA.thy` | 267 | device-DMA: confidentiality **iff** SMMU |
| `DataDiodeLive.thy` | 307 | termination / deadlock-freedom / progress |
| `unity/DataDiodeUNITY.thy` | 133 | progress restated in HOL-UNITY |
| `EthForward.thy` | 423 | end-to-end forwarding correctness, `eth.c` in scope |

Plus the C1 pipeline trial under `cparser/`. We started with *one* abstract
theory answering "does it look like the UPPAAL model"; we landed with a
spectrum from abstract through implementation, device hardware, liveness, and
functional correctness, each at a deliberately chosen altitude and trust
boundary.

## 4. Where the human effort actually went

Roughly, in decreasing order of intellectual weight and *increasing* order of
time spent:

- **Modelling decisions — the real work, modest time.** Choosing the
  abstraction and, above all, the **trust boundary**: what is `ddiode.c`'s
  responsibility vs the drivers' vs the kernel's vs the hardware's. Almost every
  pivot above is a trust-boundary decision, not a proof. This is where a domain
  expert is irreplaceable and where the LLM, left alone, defaulted to
  optimistic assumptions.

- **Expert correction — highest leverage, near-zero time.** Five short
  questions reshaped the entire development (§2). Worth stating plainly for the
  report: in a human + LLM construction loop, the scarce resource was not proof
  labour but *someone asking whether the model was honest*.

- **Proof engineering — most of the wall-clock, least of the insight.** The
  Isabelle mechanics were a build-iterate grind: `auto` vs `blast` vs explicit
  `dest` lemmas; cartouche/`\<comment>` nesting errors in `text` blocks; a
  `record` that had to move out of a locale to theory level; `dd_loop.simps`
  firing raw guards until marked `[simp del]`; and one genuinely slow failure —
  an Isabelle/ML **stack overflow** (~3 min) elaborating the explicit witness
  run in `finding2_backpressure_channel`, fixed by restructuring the chain.
  None of these were deep; all of them cost iterations. Proof *checking*, by
  contrast, is exact and fast (~2 s) — the asymmetry worth reporting is
  construction-iteration cost, not checking cost.

- **Sharing/locale engineering — a deliberate, visible cost.** Part VI's
  `ring_forwarder` locale (one drain-loop proof, two interpretations) is the
  clearest single example of effort spent *only* to avoid duplication. It is
  exactly the cost an extraction pipeline removes, and we kept it explicit so
  the comparison is fair.

- **Documentation and framing — non-trivial, and load-bearing.** The
  `Readme.md` (Statistics, Assumptions, Parts I–VI, Challenges C1–C8) is itself
  a substantial artifact; recasting the "formalisation boundary" as eight
  *challenges with responses* (✅/🟡/⬜) was where the project's honesty got
  encoded.

## 5. Themes for the report

- **Faithfulness reveals what abstraction hides.** The backpressure channel was
  invisible at the UPPAAL/abstract altitude and unmissable once the real buffer
  state was modelled. The lesson is not "abstract models are bad" but "the
  altitude is a claim, and it should be made on purpose."

- **The trust boundary is the deliverable.** Most of the value is in C1–C8 and
  the DMA `iff` — *what the proofs do and do not cover* — not in the green
  checkmarks themselves.

- **Auto-formalisation works exactly where you need it least.** The C parser +
  AutoCorres pipeline handles `ddiode.c` (the *trusted* core) end-to-end, but
  `eth.c` (the *untrusted* adversary) is un-auto-formalisable — and that
  boundary *coincides* with the trust boundary, so it costs the confidentiality
  argument nothing. The un-amortised cost is **C1**: the manual
  code-to-model transcription, which recurs per component.

- **Functional correctness is shallow; composing it by hand is not.** Part VI
  proves "the bytes are copied unchanged," yet still needs three state machines,
  a sharing locale, and a hand-threaded composition. That gap — shallow property,
  laborious manual proof — is precisely the motivation for the CoreFi / Duet
  direction (a separate, future step; the parser is not yet complete).

---

## 6. Statistics (measured where possible)

Two measurements turn this from a narrative into an evidenced report. The first
(§6.1, per-theory construction cost) is now **measured** from the session
transcripts via [`token-usage.py`](token-usage.py); the second (§6.2, the
controlled abstract-vs-implementation comparison) still needs a manual pass and
its cells remain placeholders.

### 6.1 Per-theory construction cost

The §4 claim — "proof checking is cheap; *construction iteration* is the real
cost" — is now quantified. The live agent has no token counter, but Claude Code
persists every turn's `usage` block (with a UTC timestamp and the git branch) to
a session transcript, so the cost is recoverable *after* the fact. The script
[`token-usage.py`](token-usage.py) aggregates it; the per-theory figures below
come from

```bash
python3 isabelle/token-usage.py --by-commit --path isabelle/
```

which buckets each agent turn under the commit it preceded (i.e. the work
leading up to that theory's commit). Adding `--cost` appends a USD estimate.
Costs are computed **per model**: the transcript records the model on each
turn, and this project was generated partly by **Fable 5** (when available) and
the rest by **Opus 4.8 (1M context)**. Opus 4.x rates are standard tier
(\$15 / \$75 per M input / output, \$1.50 per M cache-read, cache-writes at the
5-min/1-hour split); Fable 5's published rates are not used here (see below).

| Theory | Lines | Agent turns | Output tok | Billable input † | Est. cost ‖ | Check time |
|---|---|---|---|---|---|---|
| `DataDiode.thy` (abstract) | 478 | 51 | 220 k | 3.5 M | \$34 | ~2 s (session) |
| `DataDiodeImpl.thy` (impl) | 891 | 67 | 359 k | 14.4 M | \$54 | ~2 s (session) |
| `DataDiodeDMA.thy` (DMA) | 267 | 49 | 115 k | 9.0 M | \$24 | ~2 s (session) |
| `DataDiodeLive.thy` (liveness) | 307 | 50 | 137 k | 12.3 M | \$31 | ~2 s (session) |
| `unity/DataDiodeUNITY.thy` ‡ | 133 | 80 | 133 k | 24.1 M | \$65 | one-off `HOL-UNITY` build |
| `EthForward.thy` (Part VI) | 423 | 111 | 253 k | 33.8 M | \$81 | ~2 s (session) |

> † **Billable input is cache-dominated and tracks context size, not work.**
> It is ~99% `cache_read` — the conversation context replayed on every turn —
> so it balloons late in long sessions and is *not* a per-theory effort measure.
> **Output tokens** (text the model generated) is the better proxy for work; use
> the input columns only for cost accounting. (Whole-session totals: ~1,100
> turns, ~2.3 M output, ~480 M billable input — the cache-read multiplier is the
> headline cost fact, not the proof content.)
>
> ‡ The UNITY row also includes the "document the formalisation boundary" work
> committed alongside it, so its turn count over-counts the theory itself.
>
> Two more grounded observations. **(a)** The `EthForward.thy` build loop was
> observed directly this session: 4 `isabelle build` invocations, 3 failing —
> and **all three failures were `text`-antiquotation or reserved-name issues**
> (`\<^const>`/`\<^locale>` on a yet-undefined name; the reserved identifier
> `is_`), **none a proof-method failure**. The proofs checked on the first
> attempt; surface/syntax iteration dominated. **(b)** The `cparser`/C1 trial
> (three commits, not a `.thy` row here) cost ~323 k output over ~245 turns —
> the most expensive single sub-task, reflecting the l4v/AutoCorres-on-Isabelle2025
> debugging, not proof difficulty. The known outlier of a ~3-min Isabelle/ML
> stack overflow (the `finding2_backpressure_channel` witness run) sits inside
> the `DataDiodeImpl` bucket.
>
> ‖ **Cost is an estimate** (`token-usage.py --cost`), dominated by *cache
> reads*, not generation — see the structure below. The per-theory column
> prices each theory's bucket at the model that produced it; since those
> buckets were almost entirely Opus, the figures are effectively Opus-rate. If
> the 1M-context tier carries a long-context premium above 200 k tokens (most
> turns ran with a large context), the true Opus cost is higher.
>
> *Caveat on attribution:* turns are bucketed by the commit they preceded, so
> doc/refactor commits and the long first-session tail blur the boundaries;
> treat the per-theory split as ±1 commit, not exact.

**Whole-project cost, split by model.** Two models did the work
(`token-usage.py --by-model --cost`): Opus 4.8 generated ~1,030 turns (1.80 M
output, 467 M cache-read) and Fable 5 ~120 turns (0.58 M output, 18 M
cache-read) — Opus did **~97 % of generated output and ~96 % of cache-reads**.

| Model | Turns | Output | Cache-read | Cost |
|---|---|---|---|---|
| Opus 4.8 (standard rates) | ~1,030 | ~1.80 M | ~467 M | **≈ \$1,005** |
| Fable 5 (rate unknown — bracketed) | ~120 | ~0.58 M | ~18 M | **\$6 – \$90** |

I do not have an authoritative Fable 5 price card, so the Fable slice is
bracketed by pricing tier: **≈ \$90** if Fable is billed like Opus,
**≈ \$18** at Sonnet-like rates (\$3 / \$15, cr \$0.30), **≈ \$6** at
Haiku-like rates (\$1 / \$5, cr \$0.10). The placeholder in
[`token-usage.py`](token-usage.py) (`RATES_BY_MODEL`) sets Fable = Opus; edit
it with the real card to firm up the number.

**Re-estimated total: ≈ \$1,010 – \$1,095.** Splitting by model barely moves
it, precisely *because* Opus carried the bulk; the Opus floor (~\$1,005) is the
dominant term and Fable adds at most ~8 %.

**Where the dollars go is the real finding** (all-models view):

| Component | Tokens | Cost | Share |
|---|---|---|---|
| Cache read (context replayed each turn) | ~485 M | ~\$725 | **~66 %** |
| Cache write | ~6.2 M | ~\$185 | ~17 % |
| Output (text actually generated) | ~2.4 M | ~\$178 | ~16 % |
| Input (uncached) | ~0.1 M | ~\$2 | <1 % |

So **two-thirds of the dollar cost is paying to re-read the growing
conversation context on every turn**, not to generate proofs — and the single
most expensive commit-bucket (\$314, the long first-session documentation tail
of 234 turns) is expensive for exactly that reason, not for proof difficulty.
The genuinely proof-bearing theories are cheap (\$24–\$81 each); the two
cost centres are *long sessions* (cache-read multiplier) and the *C1
AutoCorres trial* (~\$224 across its commits — toolchain debugging, again not
proof difficulty). Practical lesson for the report: for cost, **session length
and context hygiene dominate** — far more than model choice or any proof-side
optimisation; compacting or splitting sessions would have cut the bill most.

> Note: these totals creep upward as the session itself continues (each turn
> adds cache-reads), so treat them as "≈" snapshots, not fixed figures.

### 6.2 Faithfulness cost: abstract vs implementation, same property

The headline of §5 ("faithfulness reveals what abstraction hides") deserves a
controlled comparison: take *one* property proved in both `DataDiode.thy`
(abstract) and `DataDiodeImpl.thy` (implementation) — the
secrecy/noninterference statement is the natural candidate — and put the two
proofs side by side. This isolates the cost of dropping to the faithful model
from the cost of the property itself.

| | Abstract (`DataDiode`) | Implementation (`DataDiodeImpl`) |
|---|---|---|
| Property compared | noninterference (all traces) | noninterference modulo occupancy |
| State modelled | one-slot `pkt option` | 1024-slot rings, `{len, flags, bytes}` |
| Proof lines for that property | _TBD_ | _TBD_ |
| Supporting lemmas needed | _TBD_ | _TBD_ |
| Construction iterations | _TBD_ | _TBD_ |
| What the faithful version additionally surfaced | (nothing — abstracted away) | the backpressure channel; occupancy hypothesis is *necessary* (Finding 2) |

> The qualitative result is already in hand: the abstract proof states clean
> noninterference, while the faithful proof can only state it *modulo
> occupancy* and exhibits a counterexample to the unconditional version. The
> missing piece is the quantitative cost (lines / lemmas / iterations) of that
> honesty.
