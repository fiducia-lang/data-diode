# Theorem proving vs. model checking for the data diode

Companion to [`isabelle/Readme.md`](isabelle/Readme.md) (which documents the
Isabelle theories themselves; section/challenge references below, e.g. C1, C2,
C6, point there). It collects the cross-tool comparisons and assessments —
deductive theorem proving (Isabelle/HOL) against model checking (UPPAAL), and
the automated-reasoning tooling around them:

1. the hand-rolled abstract Isabelle model vs. the original UPPAAL model;
2. *verified* timed-automata tooling (AFP) vs. UPPAAL — scoping a future C6;
3. the CParser/AutoCorres auto-formalisation effort, and the gap from it to a
   fully automated end-to-end formalisation of the whole application.

## The abstract Isabelle model vs. the UPPAAL model

`isabelle/DataDiode.thy` is an inductive-trace model built to mirror the five
UPPAAL templates, so the two can be compared head to head:

| | UPPAAL | Isabelle/HOL |
|---|---|---|
| Formalism | network of timed automata | inductively defined trace set |
| Verification | exhaustive finite-state search | machine-checked induction proof |
| State space | finite (3 packet shapes per network) | unbounded traces, no finiteness needed |
| Scheduling | committed locations make handler chains atomic | fully interleaved (a sound over-approximation) |
| Secrecy | one reachability query, *Not satisfied* | invariant + per-trace theorems |
| Noninterference | not expressible as a single query | proved via unwinding (`noninterference`) |
| Effort | model + click | model + ~100 lines of proof |

The Isabelle secrecy theorem `uppaal_query_unsatisfiable` is the exact
counterpart of the UPPAAL query `E<> ExtNetwork.observer.src == InnerEther.mac`
(expected *Not satisfied*), proved for traces of unbounded length rather than
by finite-state search.

## Verified timed automata (AFP) vs. UPPAAL — elaborating C6

Challenge C6 (timed behaviour) is the one place UPPAAL still does something the
untimed Isabelle models cannot. The natural question is whether the Isabelle
ecosystem could close that gap with a *verified* timed-automata stack. This is
a capabilities comparison from the literature and tool documentation, **not
something benchmarked in this repository** — the AFP is not installed here and
these models are untimed, so nothing below was run; it scopes a future C6
effort.

### The two stacks

- **UPPAAL** — the de-facto industrial model checker for networks of timed
  automata, in development since ~1995 (Uppsala/Aalborg). Symbolic
  zone/DBM-based, heavily engineered in C++, with a GUI, simulator and trace
  diagnostics. Specialised variants: **SMC** (statistical MC for stochastic /
  hybrid models), **TIGA** (timed games), **Stratego** (controller synthesis /
  learning), **CORA** (priced/cost-optimal TA).
- **AFP timed automata** — Simon Wimmer's `Timed_Automata` entry (TA semantics
  + the DBM/zone abstraction, with soundness and finiteness machine-checked in
  Isabelle/HOL), and **Munta**, a *fully verified, executable* TA model checker
  (Wimmer, Lammich and others) whose code is generated from the Isabelle proof.
  Munta ingests a format close to UPPAAL's and checks reachability; later work
  adds verified/certified liveness (Büchi emptiness). `MITL` (metric temporal
  logic → TA) exists as a separate, more experimental entry.

### Side by side

| Dimension | UPPAAL | AFP `Timed_Automata` / Munta |
|---|---|---|
| **Trust** | The tool is *trusted*, not verified; tool bugs are possible (some found historically). Results are believed, not proved. | The checker is *proved correct* in Isabelle; Munta emits **certificates** for both positive and negative answers, independently checkable. This is the decisive difference. |
| **Clock abstraction** | DBMs + extrapolation (LU-bounds / k-normalisation) for a finite zone graph. State of the art, highly tuned. | DBMs + extrapolation **formalised and proved sound/complete and finite** in HOL. Same algorithmic idea, with a machine-checked correctness argument. |
| **Property logic** | A TCTL *fragment*: reachability `E<> p`, safety/invariance `A[] p`, `E[] p`, `A<> p`, and leads-to `p --> q`, with clock and bounded-int constraints. No nested temporal operators. Newer versions add `sup`/`inf` quantitative queries. | **Reachability/safety** is the solid, verified core (the dual of `E<>`/`A[]`). **Liveness** (Büchi/leads-to) is more recent and via certification rather than a turnkey command. Full nested **TCTL** is *not* turnkey in either tool — UPPAAL also restricts to a fragment. |
| **Performance / scale** | Orders of magnitude faster; handles large industrial models; decades of optimisation (symbolic state space, active-clock reduction, federations). | Verified executable code (via Imperative-HOL / Isabelle-LLVM). Competitive on benchmarks but generally slower; a research-grade tool, narrower feature set. |
| **Modelling features** | Networks of TA, urgent/committed locations, broadcast/urgent channels, bounded integers, templates, C-like update functions, plus the SMC/games/priced variants. | A substantial UPPAAL-like subset (networks, integer state, the common location/channel features) aimed at reachability; no verified counterpart yet to SMC, timed games, or priced TA. |
| **Diagnostics** | Shortest/fastest diagnostic traces, interactive simulator, GUI. | Batch, textual; the payoff is the **certificate**, not interactive exploration. |
| **Composability with proof** | Standalone; a result is an external artifact you must trust or re-justify in any larger argument. | Lives *inside* Isabelle: a model-checking result can be **composed** with hand proofs, refinements, or other theories (e.g. fed into a larger IFC/refinement development like this repo's). |
| **Maturity / ecosystem** | Mature, industrial, large user base, taught widely, rich tooling. | Research-grade, smaller scope, fewer features; maintained as AFP entries that are re-checked each Isabelle release. |

### Reading of the trade-off

The two are **complementary, not competing**. UPPAAL is the right tool to
*explore and find* timed behaviour: fast, expressive within its TCTL fragment,
great diagnostics — exactly why the original
[`uppaal/DataDiode.xml`](uppaal/DataDiode.xml) model used it. The AFP stack is
the right tool to *trust a timed result with no tool in the TCB*: the checker
itself is proved correct and emits independently-checkable certificates, and
the result can be glued into a larger Isabelle development. Neither delivers
full, push-button TCTL — both live in a reachability-plus-leads-to world — so
neither subsumes the other for rich real-time temporal properties.

For this project specifically: were we to take on C6 (e.g. a *bounded
forwarding-latency* property, or a *real-time schedulability* bound feeding the
C2 liveness story), Munta/`Timed_Automata` is the natural fit precisely because
the timed result would then sit in the **same trusted framework** as the
confidentiality and progress theorems, rather than being an external UPPAAL
artifact we would have to trust separately. The cost is the engineering to
install the AFP, express the diode (and a clock/budget model) in the supported
subset, and accept reachability/leads-to rather than full TCTL.

## The CParser/AutoCorres effort, and the gap to full auto-formalisation

Everything above and in `isabelle/Readme.md` is, at bottom, a *hand-built*
model: someone read the C and the SDF and wrote the Isabelle. Challenge C1 asks
whether that hand step can be automated. We ran the seL4/Trustworthy-Systems
front-end — the **C parser** and **AutoCorres** — on the diode to find out.
Full details and reproduction are in
[`isabelle/cparser/`](isabelle/cparser/); this section summarises what it
bought and, more importantly, how far it is from auto-formalising the *whole
application*.

### What we did

On the diode drain loop (a parser-friendly rendering of `ddiode.c`'s
`OUTER_OUTPUT_CH` handler), the tools produced — **automatically**:

- a deeply-embedded **Simpl** program, with a `Guard ArrayBounds` check on
  every array access and an auto-derived `modifies` (frame) specification —
  the **C parser**;
- a **monadic-HOL** model (`diode_drain'`) plus `diode_drain'_ac_corres`, the
  machine-checked theorem tying the monad back through Simpl to the C `Call` —
  **AutoCorres**, whose abstraction step is *itself proved*.

On that generated model we then **proved, by hand**, a safety property in three
tactic lines: `diode_index_bounds` — the ring indices stay `< BUFFER_MAX`, i.e.
spatial memory safety (the auto-inserted guards never fail). So the
**C → Simpl → monad → refinement** spine is automatic; the human supplies only
the C-subset rendering, the property statement, and a short proof. Frictions
encountered: l4v is version-pinned (running it on Isabelle2025 needed MLton and
two `$L4V_ARCH`/ROOT patches), and the parser accepts only a C subset (buffers
rendered as arrays, not the original int-to-pointer addressing).

### The gap to end-to-end auto-formalisation of the *application*

The crucial point: **AutoCorres auto-formalises one link in a long chain — a
sequential C function — not the data-diode security property.** A fully
automated path from the source tree to "this system is a data diode" would have
to cover all of the following, and only the first is automatable today:

| Component of the app | Auto-formalisable? | Status / what's missing |
|---|---|---|
| `ddiode.c` function logic | ✅ yes (AutoCorres) | demonstrated on the drain loop; *full* would need `init`/`notified` too, the real pointer/MMIO addressing rather than the array rendering, and proving the **confidentiality/IFC** property (not just memory safety) on the generated monad, then transferring it to the C `Call` via `ac_corres` |
| `eth.c` driver | ⬜ no | inline asm / MMIO / DMA have no C semantics — a hardware/DMA/concurrency model must be hand-built; but `eth.c` is the *untrusted adversary*, so the task is modelling its interface, not verifying it |
| `datadiode.system` (SDF) | ⬜ no | not C; transcribed by hand to `pd_maps`/`chans`. No verified SDF→HOL exists; Microkit's own tool generates the system image, unverified |
| **System composition** (the IFC theorem) | ⬜ no | the diode property is a *whole-system* property: it needs the per-PD models + the SDF access-control + kernel capability enforcement + the SMMU/DMA model + the scheduler, glued by a refinement. This layer is exactly our hand-built `DataDiodeImpl`/`DataDiodeDMA`/`DataDiodeLive`; **no tool produces it** |
| Microkit glue / libmicrokit / event loop | ⬜ no | the `notified`/`init` dispatch and generated boot image are outside what we (or AutoCorres) modelled |
| seL4 kernel, SMMU, scheduler, timing | ⬜ no | the trusted base — discharged by the seL4 proofs (capabilities, memory safety) and assumed for the rest (C2/C4/C6/C7) |

So even with the front-end working perfectly, the automatic contribution is
**"trusted C functions → monadic HOL, with a checked refinement."** Everything
that makes it a *data-diode security argument* — the system model, the SDF
semantics, the adversary/DMA/scheduler models, and the composition theorem —
remains manual modelling plus the seL4 trusted base. There is no push-button
route from the repository to the diode theorem, and there is unlikely to be:
the security property is emergent from the architecture, not a property of any
one C function.

### The realistic end state

The achievable "maximally automated" target is therefore **hybrid**: use
AutoCorres to *generate* the model of `ddiode.c` and prove the diode's *local*
behaviour on it, then **refine** that generated model into the hand-built
system model (today's `DataDiodeImpl`), where the SDF access-control, the
untrusted-driver/DMA adversary, and the scheduler live and where the
information-flow theorem is actually stated. That would replace C1's hand
transcription of the *trusted* code with a generated, mechanically-linked model
— shrinking the trusted residue to the C parser, its C-subset semantics, and
the SDF mapping — while leaving the system-level argument exactly where it has
to be: hand-built, over an explicit adversary and an explicit trusted base.

## The Duet approach: theorem proving × model checking

> **Design note.** This section is forward-looking — it assesses Fiducia's
> intended *Duet* method, not completed work in this repo, and is written from
> a description of CoreFi (not its paper). Where it says "we already did X" it
> refers to the existing Isabelle theories, which turn out to prefigure the
> architecture.

**The architecture.** Duet splits verification across two layers:

- a **communication layer** (CoreFi), expressed as a state machine / LTS, where
  the protocol — who may send what to whom, in what order — lives. This layer
  is the natural target for **model checking**: it is control- and
  communication-heavy, and the security property (the diode: nothing flows
  inner→outer) is a property *of the protocol*, not of any one function.
- an **implementation layer** (C), where each CoreFi *event* is realised by C
  code. Duet wants only the *effect* of that code — a **summary** — lifted to
  the CoreFi level, and intends to obtain that summary by **theorem proving**.

So: prove sequential C effects up, model-check the communication across them.
This is exactly the division of labour the rest of this document keeps
circling: model checking is automatic but wants finite control; theorem
proving handles unbounded sequential data but is manual. Duet puts each engine
where it is strong.

This repo already contains both halves in embryo: `DataDiodeImpl`'s `step`/`run`
relation *is* a CoreFi-style LTS (events `OuterAct`, `DiodeRun`, … with abstract
effects), and `DiodeRun`'s effect `dd_loop` *is* a hand-written summary of
`ddiode.c` — now derivable via AutoCorres (previous section). The differences
from Duet proper: we *proved* over the LTS rather than model-checking it, and
the summary↔LTS link is asserted by hand rather than discharged as a refinement.

### Q1 — Is it reasonable? Is the summarisation doable? Who else does this?

**Reasonable: yes, and it is the textbook factoring.** Soundness rests on one
condition: the CoreFi event-effect must be a *sound abstraction* of the C — the
C event **refines** (simulates) its summary. If that refinement is proved, then
every property model-checked on the CoreFi LTS transfers to the implementation.
For safety/secrecy an over-approximating summary suffices; the summary must also
state a **frame** (what the C does *not* touch) — exactly the `modifies` spec
AutoCorres derives automatically.

**Summarisation by theorem proving: yes, doable** — a "summary" is a proven
contract / monadic abstraction of the event. AutoCorres already produces a
monadic model plus `modifies`; proving it refines a CoreFi event-effect is a
standard refinement obligation. We hand-built exactly such summaries in
`DataDiodeImpl`; the open step is to *derive* them and *prove* the refinement
rather than assert it.

**Prior art (closest first):**

- **CSP ∥ B** (Schneider & Treharne) — the classic analog: **CSP** controls
  communication/ordering and is **model-checked** (FDR); **B** machines model
  the data operations and are **proved**. This is Duet's shape almost exactly:
  CoreFi ≈ CSP (model-checked LTS), C-summary ≈ B operation (proved). *Circus*
  (Z + CSP) and **Event-B + ProB** (refinement POs discharged by proof, the
  machine model-checked/animated by ProB) are close cousins.
- **Igloo** (Sprenger, Basin et al., OOPSLA'20) — *soundly links* trace/refinement
  reasoning about a distributed protocol to **separation-logic** verification of
  the code that implements its I/O events. The protocol↔code interface is the
  event/I/O trace — precisely Duet's summary boundary, with the soundness link
  made rigorous. The most modern, on-point reference.
- **IronFleet** (MSR, SOSP'15) and **Verdi** — two-layer distributed-system
  verification: TLA-style state-machine **refinement** for the protocol over
  Hoare/Dafny (resp. Coq) code. Same two layers, but the protocol layer is
  *proved* by refinement rather than model-checked — i.e. Duet without the MC
  engine.
- **TLA+ (TLC + TLAPS)** — one spec, both engines: model-check with TLC, prove
  with TLAPS. Shows the two-engine idea but does not bridge to C.
- **Predicate-abstraction software model checkers** (SLAM/BLAST/CPAchecker,
  CEGAR) — automatically abstract C to a finite model and check it. Relevant as
  "automatic C→finite-model," but property-driven and aimed at sequential
  assertions, not a hand-designed communication LTS with proven summaries.

So Duet is well-grounded; its distinctive bet is using a *separate* model
checker for the CoreFi layer (à la CSP∥B/Igloo) while sourcing the C summaries
from a verified front-end (CParser/AutoCorres). The novelty is the *combination
and the seL4/Microkit setting*, not the paradigm.

### Q2 — Unbounded messages, and the inductive approach (arXiv:2105.06319)

**The problem.** A finite-state model checker needs the CoreFi state to be
finite, but the channels carry *unboundedly many messages over time* and the
message space can be unbounded. Per-buffer the ring is finite (1024 slots), but
the *stream* across a run is not, and that is where the secrecy property lives
("over the whole run, no inner-sourced message ever reaches the outer wire").

**What Paulson's inductive approach does.** It models a protocol as an
**inductively defined set of traces** (lists of events), one rule per agent
action plus a "spy" that can derive/forge anything from what it has seen.
Security properties are proved by **rule induction over the trace set** —
establishing an invariant for *all* traces of *arbitrary* length. There is no
state enumeration and hence **no state explosion**: unbounded sessions,
unboundedly nested messages, and an ever-growing attacker knowledge are all
handled by induction rather than by bounding. It runs in a theorem prover
(Isabelle), and is mature (decades, many protocols).

**How it applies here — and that we already did it.** `DataDiode.thy` (Part I)
*is* the inductive trace model of the diode: events = inject/handle/deliver, the
external network plays the spy, and the secrecy theorem
(`uppaal_query_unsatisfiable`: no inner-sourced packet ever reaches the
observer) is proved by induction over unbounded runs. So your collaborator's
recommendation is not just feasible — it is realised, and it is exactly the
right tool for "infinite messages in the buffer."

**Feasibility: high** for the safety/secrecy invariants the diode needs.
**The gap — and it is the important one:** the inductive approach is
**theorem proving, not model checking.** If the CoreFi layer is verified
inductively, then the "model-checking branch" of Duet is, for the unbounded-
message dimension, *actually theorem proving*. That is sound and unbounded, but
manual (invariant discovery + proof), and it forfeits the push-button
automation that motivated putting CoreFi in a model checker. The honest fork
for the CoreFi layer is therefore:

| Route | Unbounded? | Automatic? | Soundness |
|---|---|---|---|
| **A. Finite-abstract + model-check** (bound buffers/messages) | no (bounded) | yes | only up to the bound — bug-finding, unless a cutoff/abstraction theorem is proved |
| **B. Inductive trace proof** (Paulson) | yes | no (manual proof) | full — *this is `DataDiode.thy`* |
| **C. Infinite-state / parameterised MC** (regular model checking, well-structured transition systems, IC3/PDR, cutoff results) | yes | semi-automatic | full, within the technique's applicability |

A pragmatic Duet could use **A for fast bug-finding and confidence** during
design and **B for the actual unbounded guarantee** — model-check a bounded
instance, then discharge the unbounded invariant inductively. Route C is the
research-y middle path if full automation over unbounded buffers is wanted.

### Q3 — UPPAAL's symbolic extension vs. the inductive approach

UPPAAL *is* already symbolic — but over the wrong dimension for this problem.
Its **zones / DBMs** symbolically represent the dense, infinite space of
real-valued **clocks**, collapsing it to a finite symbolic zone graph. That is
abstraction of **continuous time**. UPPAAL's *data* is bounded integers and its
channels are synchronisations, not unbounded queues — so UPPAAL's symbolic
machinery does **not** address unbounded *messages/buffers* at all; to model-
check the diode in UPPAAL you would still bound the message stream.

The inductive approach abstracts a **different infinity**: unbounded **discrete
data / sessions / runs**, via induction rather than zones. So the two are
**complementary, not competing**:

| | abstracts… | how | our problem |
|---|---|---|---|
| UPPAAL symbolic (zones/DBM) | dense **time** | finite zone graph | only relevant if we add real-time properties (C6) |
| Inductive (Paulson) | unbounded **data/messages/runs** | rule induction over traces | the right tool for "infinite messages" |

For *unbounded messages*, UPPAAL-symbolic gives nothing the inductive approach
needs; the genuine automatic alternatives are **infinite-state / parameterised
model checking** (Route C above), not timed-automata zones. Conversely, if we
took on timing (bounded forwarding latency, the C2 schedulability bound), the
*time* dimension is exactly what zones — UPPAAL, or the verified Munta/`Timed_
Automata` of the previous comparison — handle, and the inductive approach does
not. A fully ambitious Duet would compose **inductive trace reasoning for the
data/communication invariant** with **zone-based reasoning for the timing
bound**, over the same CoreFi LTS.
