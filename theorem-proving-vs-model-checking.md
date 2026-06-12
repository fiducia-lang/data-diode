# Theorem proving vs. model checking for the data diode

Companion to [`isabelle/Readme.md`](isabelle/Readme.md) (which documents the
Isabelle theories themselves; section/challenge references below, e.g. C1, C2,
C6, point there). It collects the cross-tool comparisons and assessments —
deductive theorem proving (Isabelle/HOL) against model checking (UPPAAL), and
the automated-reasoning tooling around them:

1. the hand-rolled abstract Isabelle model vs. the original UPPAAL model;
2. *verified* timed-automata tooling (AFP) vs. UPPAAL — scoping a future C6;
3. the CParser/AutoCorres auto-formalisation effort, and the gap from it to a
   fully automated end-to-end formalisation of the whole application;
4. a summary of the **Duet** approach (theorem proving × model checking) that
   grew out of this work — now developed in the [`fiducia-lang/Duet`](https://github.com/fiducia-lang/Duet)
   repo.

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

This design grew out of the diode work above and is **now developed in the
[`fiducia-lang/Duet`](https://github.com/fiducia-lang/Duet)** repo ("Model
Checking Meets Theorem Proving"), grounded in the **CoreFi** manuscript
(`fiducia-lang/manuscripts/CoreFi`). It is summarised here once, since the
authoritative version lives there; the diode is its concrete witness.

**Architecture.** CoreFi is a CSP-inspired middle-layer language for seL4
MicroKit: it lifts the *communication* (channel events and the guards that
drive choices) out of the implementation and leaves the *computation* as FFI
events, building a per-PD local LTS, abstracting away local computation
(`llts → alts`), and composing into a global LTS (`glts`) fit for model
checking. Channels are bounded SPSC; well-typedness gives deadlock-freedom and
determinism (mechanised in Lean 4). This repo's `DataDiodeImpl` `step`/`run`
relation is a hand-written `glts` for the diode, with `dd_loop` the summary of
the diode PD's loop. **Duet** layers verification on top: extract the model
(CoreFi), **model-check** it to establish/synthesise invariants, and
**discharge the residual in a theorem prover**.

**The organising idea is a property-class split.**

- *Provenance / secrecy* — "no value of inner provenance reaches the outer
  wire", and payload-agnostic. Model-checkable after a data reduction, or
  provable by induction (exactly what `DataDiode.thy` does), or synthesisable
  automatically à la Basilisk (the automated form of the inductive proof).
- *Ownership* — the sDDF zero-copy buffer-ownership invariant (each buffer held
  by exactly one component). The diode runs this in miniature: a slot's `flags`
  field is an ownership token (`0` producer-owned, `1` consumer-owned), so
  Findings 2–3 are ownership-transfer bugs. It is exclusive-resource /
  separation-logic flavoured — *not* provenance — and is the residual the model
  checker hands to the theorem prover.

**Prior art** (Duet's reading list): **CSP∥B** (CSP model-checked + B proved —
and CoreFi is CSP-with-bounded-buffers, the nearest paradigm); **Igloo/SCIgloo**
(Isabelle LTS → separation-logic IOSpec → code, but the model is hand-crafted
top-down); **Basilisk** (auto provenance-invariant synthesis, but hand-written
spec, no ownership, no theorem-prover back-end); **hax/Bertie** (auto
extraction, but the whole implementation must be a pure-functional subset).
Duet's novelty is **extraction from *unmodified* systems C with only the
communication lifted, plus the ownership/provenance split across the two
engines**.

**Reducing unbounded data — exactly.** The `glts` control is finite (bounded
SPSC), but the message-value domain is not. We prefer an **exact**
(bisimulation-preserving) reduction over an over-approximation: a property then
holds on the finite model **iff** on the concrete system — a trustworthy
two-sided verdict, no spurious counterexamples. The diode's secrecy is
payload-agnostic, so its payload is **data-independent** (the Lazić–Roscoe
threshold theorem makes a small fixed domain exact for all domains) while the
header fields it branches on (packet type, MACs) are already finite —
`DataDiode.thy`'s three packet shapes are this reduction done by hand. Two
routes are one idea: a **bisimulation quotient / data-independence threshold**
*is* the exact reduction, and an **inductive preprocessor** (a cutoff theorem,
or a verified quotient) is how you prove it exact for the unbounded case — so
theorem proving makes the model finite-and-exact and the model checker checks
it, with timing. The mature exact-quotient engines are **mCRL2** (PBES +
bisimulation) and **FDR** (CSP data independence); a timed-automaton checker has
no native data quotient, so it must be fed a pre-reduced model. The honest gap:
an exact finite quotient is guaranteed only for *structured* data; for unbounded
arithmetic relations no finite quotient need exist, and there an inductive proof
of the property itself stays the only exact option.

**Closing the gap in the type system.** The structural-class requirement need
not be left to luck: a typing discipline *enforces* it — "data-independent
because it typechecks" — which is the payoff of controlling the language, and it
extends CoreFi's existing "restriction buys a guarantee" pattern. A
**data-independent / opaque payload type** (values only stored, copied,
forwarded, equality-tested — never inspected) makes the exact reduction
sound-and-complete by construction; *view types* refine this to **partial** data
independence — inspect the header, forward the payload opaquely — which fits the
diode exactly. A **linear / capability type for buffer descriptors** enforces
the ownership invariant by typing (cf. Rust ownership), the resource analogue of
CoreFi's session-typed deadlock-freedom. The discipline is **gradual, not
total**: check the data-independent / linear fragments automatically, and for
genuinely data-dependent fragments emit an explicit **residual obligation**
(supply an abstraction + a sound/exact-simulation proof), keeping the trusted
base auditable. The obligations move to a once-proved, Lean-4-mechanised
type-soundness theorem plus the type checker.

**Timing / the scheduler.** Budget β and period δ (abstracted away in CoreFi
today) re-enter as **attributes on `glts` locations**, with timed properties
reasoned about through the **refinement relation** — unexplored, to be
revisited. This is where challenge **C2** lives: the diode's liveness needs the
scheduler to grant enough budget for the diode to outpace the producer — the
*rate condition*, a property of the *timed* scheduler, not of `ddiode.c` or the
untimed `glts`. It is the reason to reach for UPPAAL: its data-abstraction
front-ends (CEGAR; the UPPAAL-PORT component abstraction, which mirrors `alts`;
predicate abstraction; abstract-interpretation slicing; PBES quotients) reduce
the data *while keeping the clocks*, so data and timing stay in one timed
framework.

**Abstraction vs. induction**, the recurring trade behind all of the above:

| | UPPAAL + data abstraction | Inductive proof (Paulson) |
|---|---|---|
| Strategy | reduce data to finite, then finite-state MC | induct over unbounded data directly |
| Automation | (semi-)automatic (CEGAR; Basilisk for provenance) | manual |
| Unbounded data | only if a finite abstraction exists / converges | unconditional |
| Soundness | over-approx + CEGAR, or **exact** (bisimulation quotient) | always sound |
| Timing | native — keeps the clocks | none — untimed |
| Trust | abstractor + UPPAAL trusted | machine-checked |

The through-line: push each obligation to where it is cheapest and most
trustworthy — **types** close structural-class gaps by construction, the
**model checker** does the finite (timed) check, and the **theorem prover**
handles only the residue (unbounded-arithmetic invariants, ownership not caught
by linearity, and the meta-theorems).
