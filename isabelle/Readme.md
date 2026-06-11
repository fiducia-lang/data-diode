# Isabelle/HOL Model of the Data Diode

An Isabelle/HOL formalisation of the data diode application, built as a
comparison with the UPPAAL timed-automata model in
[`uppaal/DataDiode.xml`](../uppaal/DataDiode.xml) (issue #13).

Following the inductive approach of Paulson, *The Inductive Approach to
Verifying Cryptographic Protocols* ([arXiv:2105.06319](https://arxiv.org/abs/2105.06319)),
the behaviour of the system is formalised as an inductively defined set of
traces: `ddiode evs s` holds iff the event list `evs` is a possible run of the
system ending in state `s`. Security properties are then proved by rule
induction over this definition.

## The model

[`DataDiode.thy`](DataDiode.thy) mirrors the five UPPAAL templates:

| UPPAAL template | Isabelle counterpart |
|---|---|
| `ExtNetwork` (attacker) | `ExtInject` rule + `observer` state field |
| `OuterEther` | `outer_handle_*` and `outer_deliver` rules |
| `DataDiode` | `diode_transfer` rule (outer → inner **only**) |
| `InnerEther` | `inner_input`, `inner_handle_*`, `inner_deliver` rules |
| `IntNetwork` | `IntInject` rule + `delivered` ghost history |

Packets are `(dest, src, type)` records with the same MAC constants and packet
types (`IPV4`, `DATA`, `FWD`) as the UPPAAL global declarations, and the
injected packets are exactly those built by the two `update_rbd` functions.
Buffers guarded by an availability flag (`rbd`/`tbd`) are modelled as
`pkt option` (`None` = available). As in the UPPAAL model (and in `ddiode.c`,
where the inner-to-outer branch is commented out), `InnerEther`'s `out_buf` is
written on internal `FWD` packets but the `inner_out` channel has no receiver —
that buffer is a sink, which is precisely the diode property.

One deliberate difference: where UPPAAL's committed locations make each
irq-handle-deliver chain atomic, the Isabelle model lets every synchronisation
interleave freely. This only *adds* behaviours, so the safety properties
proved here also cover the stricter UPPAAL scheduling.

## Properties proved

1. **Secrecy of internal data** — `uppaal_query_unsatisfiable` is the exact
   counterpart of the UPPAAL query

   ```
   E<> ExtNetwork.observer.src == InnerEther.mac
   ```

   (expected: *Not satisfied*). In Isabelle it is the theorem that **no**
   trace, of **any** length, reaches a state in which the external observer
   holds a packet whose source is the inner NIC. `observer_only_outer`
   strengthens this: everything the attacker ever sees was stamped by the
   outer driver itself.

2. **Trace-level (LTL-style) secrecy** — `outer_deliveries_safe`: at every
   point of every trace, every packet delivered to the external network has
   `src = OuterMac`; this matches the box-property formulation in
   [`properties.md`](../properties.md).

3. **Noninterference** — `noninterference` /
   `observer_independent_of_internal`: purging *all* internal-network and
   diode-internal events from a trace yields another valid trace with the
   same external view (Goguen–Meseguer style, proved via the two unwinding
   lemmas `high_invisible` and `low_sim`). So internal activity cannot
   influence external observations at all — not even through blocking or
   backpressure. UPPAAL cannot state this two-trace property as a single
   reachability query.

4. **Liveness sanity checks** — `ext_packet_reaches_internal` and
   `attacker_observes_replies` exhibit concrete traces showing the diode does
   forward external packets inward and the outer driver does answer requests,
   so the secrecy theorems are not vacuous.

## Checking the proofs

- Install [Isabelle2025](https://isabelle.in.tum.de/) (no AFP dependencies are
  needed; the session sits directly on HOL).
- From the repository root, run

  ```bash
  isabelle build -d isabelle -v DataDiode
  ```

  (on macOS the binary lives at `/Applications/Isabelle2025.app/bin/isabelle`).
  The session checks in a few seconds.
- To browse interactively: `isabelle jedit -d isabelle DataDiode.thy`.

## Comparison with the UPPAAL model

| | UPPAAL | Isabelle/HOL |
|---|---|---|
| Formalism | network of timed automata | inductively defined trace set |
| Verification | exhaustive finite-state search | machine-checked induction proof |
| State space | finite (3 packet shapes per network) | unbounded traces, no finiteness needed |
| Scheduling | committed locations make handler chains atomic | fully interleaved (a sound over-approximation) |
| Secrecy | one reachability query, *Not satisfied* | invariant + per-trace theorems |
| Noninterference | not expressible as a single query | proved via unwinding (`noninterference`) |
| Effort | model + click | model + ~100 lines of proof |
