# Comparing the Isabelle proofs with the UPPAAL model

Extracted from [`isabelle/Readme.md`](isabelle/Readme.md). Two comparisons:
the hand-rolled abstract Isabelle model against the original UPPAAL timed-
automata model ([`uppaal/DataDiode.xml`](uppaal/DataDiode.xml)), and a
forward-looking comparison of *verified* timed-automata tooling (AFP) against
UPPAAL. The Isabelle theories themselves are documented in
[`isabelle/Readme.md`](isabelle/Readme.md); section/challenge references below
(e.g. C2, C6) point there.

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
