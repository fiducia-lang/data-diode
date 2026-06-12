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

> Grounded in the CoreFi manuscript (`fiducia-lang/manuscripts/CoreFi`, OOPSLA '26)
> and the Duet sketch (`fiducia-lang/Duet`, "Model Checking Meets Theorem
> Proving", CAV '27 target — currently a design skeleton). The data-diode
> Isabelle theories in this repo are an *independent, hand-built* instance of
> exactly the kind of model these papers aim to produce, so they make a useful
> concrete reference point.

### The architecture, as the sources actually define it

**CoreFi** is a CSP-inspired *middle-layer orchestration language* for seL4
MicroKit. A *system program* declares memory regions, protection domains, and
**bounded SPSC channels** (asynchronous = bounded FIFO, drop-on-full /
block-on-empty; or synchronous rendezvous, priority-ordered so cycles — hence
deadlocks — are ruled out by construction). A per-PD *process program*
orchestrates the control flow in CSP style (event prefix, guards, external
choice, recursion; internal choice deliberately omitted to stay deterministic).
The leaves are **computation events** — named blocks of assignments and
**external C calls via FFI** (e.g. `send_frame()@./eth.c`) — and **channel
events** `c?x` / `c!e`. The operational semantics builds a per-PD **local LTS
(`llts`)**, lifts it to an **abstracted LTS (`alts`)** that *hides the
unobservable local computation*, keeping only communication events and the
guards that influence global choices, and composes the `alts`s by interleaving
into a **global LTS (`glts`)** — "which then fits well as a model checking
problem." Well-typedness gives deadlock-freedom and determinism (mechanised in
**Lean 4**), and a well-typed program can be rewritten into a choreography.

So CoreFi *is* the model-extraction front-end: it lifts the communication out
of the C while leaving the computation in place, and emits a composable LTS.
The diode is its running example, and our `DataDiodeImpl` `step`/`run` relation
is essentially a hand-written `glts` for it (events with abstract effects;
`DiodeRun`'s effect `dd_loop` is the summary of the `dd` PD's loop).

**Duet** ("model checking meets theorem proving") is the verification method on
top: *automatically extract* the model (via CoreFi), **model-check** it to
synthesise candidate invariants (provenance-style, à la Basilisk, or IC3/PDR),
then **discharge the residual obligations in a theorem prover** — the ones the
model checker cannot, namely infinite-state and **resource-ownership**
invariants (its motivating target is the sDDF zero-copy *buffer-ownership*
invariant: every DMA buffer is held by exactly one component at all times — a
separation-logic / capability property, not a provenance one). The data diode
runs this same protocol in miniature: each channel slot's `flags` field is an
ownership token (`0` = producer-owned/free, `1` = consumer-owned/ready),
transferred by write-then-set-1 and drain-then-set-0 — so **Findings 2–3 are
ownership-transfer bugs** (on destination-full, `ddiode.c` advances its index
without clearing the flag, leaving the slot's ownership inconsistent). TP plays
*two*
roles, matching the two framings in play: (a) **summarising** each computation
event's effect up to the CoreFi level (your framing), and (b) **closing**
invariant obligations the MC leaves open (the Duet paper's framing).

### Q1 — Is it reasonable? Is the summarisation doable? Who else does this?

**Reasonable, yes.** The soundness hinge is unchanged: a computation event's
CoreFi-level *effect* must be a sound abstraction of the C — the C **refines**
the summary — and the summary must carry a **frame** (what the C does *not*
touch), exactly the `modifies` clause AutoCorres derives. Given that, invariants
established on the `glts` transfer to the implementation. CoreFi's `alts` step
(hiding local computation, keeping communication + impactful guards) is the
*place* the summary plugs in: theorem proving needs only to establish how each C
event sets the choice-relevant guards (the diode's `rx`, `wrap`, `err`, `pass`)
and what it does to buffer state — not full functional correctness.

**Doable by proof: yes** — that is exactly the AutoCorres summary + `modifies`
we demonstrated in `isabelle/cparser/` (the previous section), and the diode's
hand-written `dd_loop` is such a summary already; the open step is to *derive*
it and *prove* the refinement instead of asserting it.

**Prior art — read directly off Duet's own reading list, closest first:**

- **CSP ∥ B** (Schneider & Treharne) — the classic shape Duet generalises:
  CSP controls communication and is **model-checked** (FDR); B machines model
  data operations and are **proved**. CoreFi *is* CSP-with-bounded-buffers, so
  this is the nearest paradigm; Duet adds automatic extraction and an ownership
  property class.
- **Igloo / SCIgloo** (Sprenger, Basin; Arquint et al., CCS '25) — the closest
  modern system: an Isabelle/HOL protocol LTS, refined down to a separation-
  logic **IOSpec** that a code verifier (Gobra) checks the implementation
  against, so protocol invariants *lift* to the code for free. This is "MC-meets-
  TP via refinement" at production scale — **but the LTS is hand-crafted
  top-down from protocol docs.** Duet's bet is to *extract* the equivalent model
  bottom-up from the seL4 implementation instead.
- **Basilisk / Kondo** (OSDI '25/'24) — automatic synthesis of inductive
  *provenance* invariants for async state machines in Dafny. Duet plans to reuse
  this for its model-checking phase — **but Basilisk needs a hand-written Dafny
  spec (no extraction), stays in SMT (no TP backend), and provenance invariants
  do not capture ownership.**
- **hax / Bertie** (CCS '25) — automatic model *extraction* from Rust to
  multiple provers — **but requires the whole implementation (computation
  included) rewritten in a pure-functional subset.** Duet's lighter contract:
  only the *communication* must be lifted into CoreFi; the computation C is left
  untouched.

So Duet's novelty is not the TP×MC combination (CSP∥B, Igloo have it) nor
invariant synthesis (Basilisk) nor extraction (hax) individually — it is
**extraction from *unmodified* systems C with only the communication lifted,
plus an ownership/provenance split across TP and MC**, in the seL4/MicroKit
setting. The summarisation-via-proof is well-precedented; it is the Igloo
IOSpec↔code link, run bottom-up.

### Q2 — Unbounded messages, and the inductive approach (arXiv:2105.06319)

First, a correction the sources force: **CoreFi channels are bounded** (SPSC
FIFO, drop-on-full). So "infinite messages" is *not* unbounded buffer capacity;
it is (i) an unbounded/large **message-value domain** and (ii) **unbounded
runs**. These need different treatment:

- **Unbounded runs over finite state need no induction** — a model checker
  already explores the finite `glts` (its cycles *are* the unbounded runs). The
  inductive approach earns its keep only when the **state itself is infinite**,
  i.e. the message-value domain is unbounded (payloads, sequence numbers,
  unboundedly many distinct messages).

**What Paulson's inductive approach does.** It models a protocol as an
*inductively defined set of traces*, one rule per action plus a Dolev-Yao
"spy", and proves invariants by **rule induction over traces of arbitrary
length** — unbounded sessions, unboundedly nested messages, ever-growing
attacker knowledge, with **no state enumeration and no state explosion**. It is
theorem proving (Isabelle), and it is *exactly what `DataDiode.thy` already
does* for the diode: the secrecy theorem is proved by induction over unbounded
runs.

**How it maps onto Duet, and the three routes.** The diode's security property
is a **provenance** invariant — "no value of inner provenance ever reaches the
outer wire" — and it is **payload-agnostic** (the diode forwards without
inspecting). That has three sound treatments for the unbounded-value problem:

| Route | Technique | Automatic? | This repo / Duet |
|---|---|---|---|
| A | **data-independence** (CSP theory, Lazić/Roscoe): payload-agnostic ⇒ a *fixed small* data domain is sound for *all* domains ⇒ finite `glts` ⇒ model-check | yes | the abstraction principle; in the UPPAAL workflow realised by bounding the domain or the symbolic tool above |
| B | **manual inductive proof** (Paulson) | no (manual) | **= `DataDiode.thy`** |
| C | **automatic inductive invariant synthesis** (Basilisk: provenance invariants) | yes-ish (hints) | Duet's planned MC phase |

So your collaborator's recommendation is well-founded — and route C (Basilisk)
is precisely the *automated* form of route B (Paulson): both prove inductive
invariants of the protocol; Paulson by hand in a prover, Basilisk by synthesis
in Dafny. **Feasibility is high** for the diode's provenance/secrecy invariant
(we did it by hand; Basilisk would likely synthesise it). **The real gap is the
other property class:** the sDDF *buffer-ownership* invariant Duet targets is
**not** provenance and **not** payload-agnostic — it is exclusive resource
ownership, which neither data-independence nor provenance-synthesis captures.
That is the residual the model checker hands to the **theorem prover**
(separation logic / capabilities), and it is the whole reason Duet needs the TP
side rather than model checking alone.

### Q3 — UPPAAL's symbolic extension vs. the inductive approach

UPPAAL is symbolic, but over the wrong dimension. Its **zones / DBMs** finitely
represent the infinite space of real-valued **clocks** — an abstraction of
**dense time**. CoreFi's channels carry *data*, not clocks, and the diode has
no timing requirement, so zone-symbolic UPPAAL contributes nothing to the
"infinite messages" problem; you would still have to bound the message domain.

The right comparison is by *which infinity each technique abstracts* — and,
because CoreFi is CSP-based, the data axis has a *native* symbolic technique
that is a far better fit than timed zones:

| Infinity | Symbolic / abstract treatment | Tool |
|---|---|---|
| dense **time** | zones / DBMs | UPPAAL; verified Munta/`Timed_Automata` |
| unbounded **message values** | **data-independence** (Lazić/Roscoe); data abstraction | CSP theory; a UPPAAL-based symbolic tool (TBD) |
| unbounded **runs / sessions / provenance** | rule **induction** (Paulson); provenance-invariant **synthesis** (Basilisk) | Isabelle; Basilisk |

Two clarifications on how this maps onto the Fiducia toolchain (the `glts` is
model-checked in **UPPAAL** — currently untimed):

- **UPPAAL's DBM/zone machinery is UPPAAL's *timed* engine** (the clock
  dimension). It is *not* the "symbolic extension" relevant to unbounded
  *messages*; that is a **separate tool built on UPPAAL** (identification and
  comparison with the inductive approach is left open below).
- **Timing is not modelled by a separate scheduler automaton.** The plan is to
  attach each PD's **budget β** and **period δ** as **attributes on its `glts`
  locations**, and to reason about the resulting timed properties through the
  **refinement relation** — currently unexplored, to be revisited. CoreFi today
  declares `(pri, irq, β, δ)` with "β and δ abstracted away for now", so this is
  the natural place the time dimension re-enters.

This is the home of challenge **C2**: the diode's liveness needs both the
protocol-level progress (`productive_progress` / `bounded_rounds`) **and** the
scheduler granting enough budget for the diode to outpace the producer — the
*rate condition*, which is a property of the (future) timed `glts`, not of
`ddiode.c` or the untimed `glts`. A maximally ambitious Duet composes all the
engines over one extracted `glts`: data-independence/induction for the
data-and-provenance invariant, separation-logic theorem proving for the
ownership invariant, and timed reasoning (budget/period on `glts` locations,
via refinement) for the rate/liveness condition (and any forwarding-latency
bound, C6).

### Symbolic UPPAAL (data abstraction) vs. the inductive approach

The "symbolic extension of UPPAAL" meant here is **not** the DBM/zone clock
machinery; it is a family of **data-abstraction front-ends** that reduce
UPPAAL's bounded-data limitation by collapsing large/infinite *data* to a
finite model, so UPPAAL's (timed) finite-state engine can then check it. The
candidates under consideration:

- **Predicate abstraction → heuristic guides** ("Using Predicate Abstraction to
  Generate Heuristic Functions in UPPAAL", directed model checking with pattern
  databases) — abstracts complex variable structures, primarily to *guide the
  search* and fight state explosion.
- **Compositional abstraction refinement (CEGAR) for timed systems** —
  start coarse, refine the finite data approximation against spurious
  counterexamples until the property is proved or a real counterexample found.
- **UPPAAL PORT / component-based abstraction** (SaveCCM/REMES) — abstract the
  *data flow between components* into finite-state interface behaviours, then
  let UPPAAL check the timing. (Structurally this is what CoreFi's `alts`
  already does by hiding local computation behind communication interfaces.)
- **SystemC → UPPAAL via abstract interpretation** — slice and over-approximate
  large variable spaces into a small valid finite design for UPPAAL.
- **PBES (parameterized Boolean equation systems) + bisimulation quotient** —
  resolve an infinite data domain into a finite bisimulation quotient before
  passing the timing constraints forward.

All five share one strategy: **abstract data → finite → (timed) model-check.**
This is the exact dual of Paulson's inductive approach, which **reasons over
unbounded data directly with no finiteness assumption**. Side by side:

| | UPPAAL + data abstraction (the five above) | Inductive proof (Paulson) |
|---|---|---|
| Strategy | reduce infinite data to a finite model, then finite-state MC | induct over unbounded traces directly |
| Automation | (semi-)automatic — CEGAR loop / push-button | manual proof (Basilisk automates the *provenance* subclass) |
| Unbounded data | only if a precise-enough finite abstraction **exists** / CEGAR **converges** | unconditional — no finiteness needed |
| Soundness | over-approx (predicate abstraction, abstract interpretation; spurious CEx → CEGAR) or **exact** (bisimulation quotient) | always sound |
| **Timing** | **native** — it is still UPPAAL, clocks and all | **none** — untimed; cannot express the β/δ rate condition |
| Counterexamples | yes — concrete diagnostic traces (great for debugging) | no — a failed proof is not a counterexample |
| Trust | the abstraction **and** UPPAAL are *trusted*, not verified | machine-checked in a prover |
| Effort | low; automatic | high; but unbounded generality + a checked guarantee |

**The decisive axis for Fiducia is timing.** Because these are *UPPAAL*
abstractions, they keep the clocks — so once β/δ re-enter as `glts`-location
attributes, the data+timing problem stays inside **one** timed framework:
abstract the data to finite, keep the timing, check the rate/latency property.
The inductive approach handles unbounded data but is **untimed**, so it cannot
express the rate condition at all. That makes the data-abstraction route the
natural fit for your plan, with induction as the complement where it is needed:

- **For the diode's provenance/secrecy invariant** (payload-agnostic), a finite
  abstraction *trivially exists* — slice the payload away — so any of these
  tools handles it automatically, and keeps timing. Induction (= `DataDiode.thy`)
  and Basilisk also handle it; here abstraction is the cheaper, timed-compatible
  route.
- **For richer data invariants** where no finite abstraction converges (unbounded
  counters, arithmetic relations on sequence numbers), the abstraction tools may
  fail to terminate; induction has no such limit. This is induction's edge.
- **Trust:** these abstractions are *unverified* front-ends to a *trusted* tool,
  so a "verified" answer is only as trustworthy as UPPAAL + the abstractor —
  unlike induction (Isabelle) or the verified Munta. The bisimulation-quotient
  route (PBES) is exact, narrowing the soundness gap when a finite quotient
  exists.

**Net.** For the *timed* CoreFi model you are heading towards, UPPAAL +
data abstraction (especially CEGAR, and the component-interface style that
mirrors `alts`) is the coherent single-framework choice, at the cost of trusting
the abstraction. The inductive approach is the fallback for unbounded-data
invariants that resist finite abstraction, and the route to a *machine-checked*
guarantee — which is exactly the trade this whole document keeps surfacing:
automatic-but-trusted-and-finite vs. manual-but-verified-and-unbounded.

### Toward an exact reduction (the preferred route)

The preference here is for an **exact** reduction, not an over-approximation —
the right instinct for a security argument. An exact, bisimulation-preserving
reduction yields a finite model on which a property holds **iff** it holds on
the concrete system: *both* "secure" and "insecure" verdicts are trustworthy,
with no spurious counterexamples and no CEGAR loop. Two routes are in view, and
they converge.

**Route 1 — exact data quotient (bisimulation / data independence).** Quotient
the data by an equivalence the transitions and the property cannot distinguish;
if the quotient is finite it is bisimilar to the concrete and exact for the
temporal logic. Two structured cases make this tractable — and they are exactly
the diode's:

- **Data independence** (Lazić & Roscoe): a system that only stores, copies and
  tests-equality of values — never inspecting them — admits a **threshold
  theorem**: checking a small fixed domain is exact for *all* domains. The diode
  forwards payloads without inspecting them, so the payload is data-independent
  and reduces exactly; the header fields it does branch on (`type ∈
  {IPV4,DATA,FWD}`, the finite MAC set) are already finite. So the message space
  collapses to a small *exact* instance — `DataDiode.thy` already uses just three
  packet shapes, which is this reduction by hand.
- **Symmetry / bisimulation reduction**: where values or components are
  interchangeable, the symmetry quotient is exact. The mature off-the-shelf
  toolchain for exact data+fixpoint reduction is **mCRL2** (PBES + bisimulation
  reduction, with timed extensions); **FDR** implements data independence
  directly for CSP — and CoreFi is CSP-inspired, so the principle transfers. The
  catch: UPPAAL has *no native data quotient*, so "in UPPAAL" means feeding it a
  pre-reduced finite model.

**Route 2 — the inductive step as a preprocessor.** Use theorem proving to
*establish the exact reduction once*, then let UPPAAL check the finite instance
(keeping the clocks). This is the same induction recommended earlier,
repositioned: instead of proving the *property* by induction, prove the
*reduction* —

- a **cutoff theorem** ("a buffer of size K and N distinct messages suffice for
  all sizes and all streams", by induction on the structure), after which UPPAAL
  checks the cutoff instance; or
- a **verified abstraction** (prove in Isabelle/Lean that the finite quotient is
  bisimilar to the concrete `glts`), after which UPPAAL checks the quotient.

**The two routes are one idea.** A bisimulation quotient / data-independence
threshold *is* the exact reduction; the inductive preprocessor is *how you prove
it exact* for the unbounded case a model checker cannot reach unaided. The
division of labour is then precisely Duet's, applied to the abstraction rather
than the property: **theorem proving makes the model finite-and-exact; UPPAAL
model-checks it (with timing).** The diode is the easy witness — payload data
independence makes the reduction almost free.

The honest gap: an exact finite quotient is guaranteed only for *structured*
data (data-independent, symmetric, or otherwise finite-quotient). For data with
unbounded arithmetic relations no finite exact quotient need exist, and there
the inductive proof of the *property itself* (`DataDiode.thy`) stays the only
exact option. And because UPPAAL has no built-in exact data-reducer, the
preprocessor is something Duet would build — or borrow from mCRL2/FDR — which is
a concrete, well-scoped next step rather than off-the-shelf today.

### Closing the gap in the type system

The gap above — that an exact finite quotient is *guaranteed* only for
structured data — is not a limitation to accept; in a language you control it is
something to **enforce in the type system**. This is the real payoff of
designing CoreFi rather than reverse-engineering C: a typing discipline turns
"this program *happens* to be data-independent" into "this program is
data-independent *because it typechecks*", so the exact reduction applies to
every well-typed program with no per-program proof.

It is exactly the move CoreFi already makes — each restriction buys a guarantee
(SPSC ⇒ race-free; priority-ordered synchronous channels ⇒ no cyclic calls;
no internal choice ⇒ deterministic; well-typedness ⇒ deadlock-freedom +
determinism, mechanised in Lean 4). Two further type disciplines close the
remaining gaps:

- **Data-independent / opaque payload type.** Lazić & Roscoe's data independence
  *is* a typing condition: values of the type may only be stored, copied,
  forwarded and (optionally) equality-tested — never inspected. It carries a
  **threshold theorem**: a small fixed domain is exact for *all* domains.
  Typing forwarded payloads this way makes the **exact** finite reduction
  sound-and-complete for every well-typed program. The diode is the best case —
  it forwards without even equality-testing payloads (threshold = one symbolic
  value) and branches only on already-finite header fields — and such a type
  would *reject* a diode that inspects content, which is the correct discipline
  for a diode.
- **Linear / capability type for buffer descriptors.** A linear (affine) type
  enforces "each buffer is held by exactly one component at a time — no aliasing,
  no duplication": the sDDF **buffer-ownership** invariant, by typing, the way
  Rust's ownership gives memory safety. This converts ownership from a
  separation-logic proof obligation (the residual otherwise handed to the
  theorem prover) into a by-construction guarantee — the resource analogue of
  the session-typed discipline that already gives CoreFi deadlock-freedom.

**Where the trust goes.** The obligations do not vanish; they move to (i) the
**type-soundness meta-theorem**, proved *once* and mechanised (Lean 4), and
(ii) the typechecker — one proof covering all well-typed programs, a far better
position than per-program proofs or trusting an unverified abstraction. The
cost is **expressiveness**: data independence and linearity are *sufficient, not
necessary*, so some safe-but-data-dependent or aliasing programs are rejected.
In this domain those restrictions are mostly desirable (a diode should not
inspect content; channel buffers should not be aliased), which is why the bet
pays off here.

**The through-line.** This is the whole strategy in one sentence: push each
obligation to where it is cheapest and most trustworthy. **Types** close the
structural-class gaps by construction (data independence ⇒ exact reduction;
linearity ⇒ ownership); the **model checker** (UPPAAL, with timing) does the
finite check; the **theorem prover** handles only what neither can — genuinely
unbounded-arithmetic invariants, and the type-soundness meta-theorem itself.
"A language we control" is the lever that makes the *exact* route the default
rather than a lucky case.
