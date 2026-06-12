# Isabelle/HOL Models of the Data Diode

Two Isabelle/HOL formalisations of the data diode application (issue #13):

1. [`DataDiode.thy`](DataDiode.thy) — an **abstract model**, built as a
   comparison with the UPPAAL timed-automata model in
   [`uppaal/DataDiode.xml`](../uppaal/DataDiode.xml) (Part I below);
2. [`DataDiodeImpl.thy`](DataDiodeImpl.thy) — an **implementation-level
   model** derived directly from the original code and system description:
   `ddiode.c`, `include/util.h` and the Microkit SDF `datadiode.system`,
   with the Ethernet drivers (`eth.c`) treated as untrusted adversaries
   (Part II below). This model surfaces real findings that the
   abstract/UPPAAL view hides, including a backpressure channel from the
   inner to the outer side.

Both theories are in one session. Check them with

```bash
isabelle build -d isabelle -v DataDiode
```

(Isabelle2025, plain HOL, no AFP dependencies; the session checks in a few
seconds. On macOS the binary lives at
`/Applications/Isabelle2025.app/bin/isabelle`. To browse interactively:
`isabelle jedit -d isabelle isabelle/DataDiode.thy`.)

---

# Part I: the abstract model (comparison with UPPAAL)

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
   lemmas `high_invisible` and `low_sim`). UPPAAL cannot state this two-trace
   property as a single reachability query.

4. **Liveness sanity checks** — `ext_packet_reaches_internal` and
   `attacker_observes_replies` exhibit concrete traces showing the diode does
   forward external packets inward and the outer driver does answer requests,
   so the secrecy theorems are not vacuous.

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

---

# Part II: the implementation-level model

[`DataDiodeImpl.thy`](DataDiodeImpl.thy) is a from-the-sources verification of
the data diode, written without reference to the UPPAAL model. It is derived
from:

- **`datadiode.system`** — protection domains, memory-region mappings and
  channels, transcribed one-to-one (Part 1 of the theory);
- **`ddiode.c`** — the drain loop of `notified(OUTER_OUTPUT_CH)` transcribed
  faithfully (`dd_loop`), including the exact flag protocol, the index
  arithmetic mod `BUFFER_MAX`, the *conditional* source-flag clear, and the
  commented-out `INNER_INPUT_CH` branch (a no-op);
- **`include/util.h`** — the channel-buffer layout: 1024 slots of 2 KB, each
  with a `{data_length, flags}` descriptor; `mycpy` copies exactly
  `data_length` bytes, so the model keeps residual destination bytes;
- **`eth.c`** — *reviewed* to confirm the protocol (produce: `flags := 1`,
  consume: `flags := 0`, drop when full) but **not trusted**.

**Verification posture.** The trusted computing base is `ddiode.c` plus the
SDF. The drivers `eth_outer`, `eth_inner` and the `simulate` PD are modelled
as adversaries: at any time they may rewrite exactly the regions the SDF maps
into them and signal exactly their SDF channels. Every confidentiality
theorem holds even if `eth.c` is buggy or malicious. Documented assumptions:
sequentially consistent memory, handler activations atomic up to an arbitrary
iteration bound (the `fuel` label parameter, which also makes every loop
prefix — i.e. preemption — a reachable state), zero-initialised memory
regions.

## Verified guarantees

1. **`outer_memory_confidentiality`** (Theorems 1–2): the only write the
   diode ever performs on externally readable memory is the constant flag
   clear; consequently every payload in `eth_outer_output` is either the
   zero-initialised content or one the *outer side itself* wrote. No inner
   payload byte can ever appear in outer-side memory.
2. **`diode_forwards_verbatim`** (Theorem 3): whatever the diode writes
   inward is a verbatim copy (length + payload prefix) of an occupied
   `eth_outer_output` slot; the diode invents and modifies nothing.
3. **`diode_signals_inner_only`, `inner_notification_noop`** (Theorem 4):
   the diode's only notification goes inward; the inward notification it
   receives has no effect — matching the commented-out branch of `ddiode.c`.
4. **`outer_independent_of_inner_payloads`** (Theorem 5, noninterference
   modulo occupancy): two runs whose outer-side and diode steps match, and
   whose inner-side steps agree on buffer *occupancy* (flags) only, produce
   identical outer-buffer evolution — inner packet *contents* can never
   influence the outer side. The hypotheses are tight (see Finding 2).

## Findings

All three findings are machine-checked theorems in the theory.

- **Finding 1 — `eth_clk` is shared writable between the two sides**
  (`finding1_clk_shared`, from the SDF). The clock MMIO page is mapped `rw`
  into both `eth_outer` and `eth_inner` — a shared region that bypasses the
  diode entirely. (The UPPAAL model's declaration comment "There should be no
  shared memory locations between outer and inner ethernet devices" is, as a
  statement about the SDF, currently false.) Isolation therefore also rests
  on trusting both `eth.c` instances' use of the clock registers.
  *Recommendation:* separate clock pages per NIC, or a dedicated clock-driver
  PD.

- **Finding 2 — a backpressure storage channel from inner to outer**
  (`finding2_backpressure_channel`, from `ddiode.c`). The diode clears
  `bd->flags` in `eth_outer_output` *only if* the destination slot in
  `eth_inner_input` was free — and `eth_inner` controls that buffer. So the
  inner side controls whether a flag the outer driver reads gets cleared:
  strict noninterference **fails** for the implementation. The theorem
  exhibits two runs, identical in all outer-side and diode steps, that end
  with observably different outer buffers (~1 bit per skipped slot). The
  abstract model of Part I (like the UPPAAL model) has no backpressure, which
  is exactly why its full-noninterference theorem cannot transfer to the
  implementation.

- **Finding 3 — skipped-but-flagged slot on destination-full** (same
  witness). In the destination-full branch, `ddiode.c` has already advanced
  `outer_output_index` past the current slot but breaks *without* clearing
  its flag: the packet is neither dropped nor delivered. It sits until the
  index wraps (1023 slots later), is then delivered stale and out of order,
  and in the interim `eth_outer` drops traffic at that slot ("dropping
  packet, no space in channel buffer").

*Remediation for Findings 2 and 3:* in the destination-full branch, clear
`bd->flags` and continue — i.e. drop the packet. A diode should prefer loss
to backpressure. With that change Theorem 5 holds with no hypothesis on
inner-side behaviour at all (full noninterference for buffer memory), and no
slot is ever skipped-but-flagged.

## Comparison of the two Isabelle models

| | `DataDiode.thy` (abstract) | `DataDiodeImpl.thy` (implementation) |
|---|---|---|
| Source of truth | UPPAAL model | `ddiode.c` + `datadiode.system` |
| Buffers | one-slot `pkt option` | 1024-slot rings, `{len, flags, bytes}` descriptors |
| Drivers | benign, fixed protocol | adversarial (arbitrary writes to mapped regions) |
| TCB | whole model | `ddiode.c` + SDF only |
| Noninterference | holds unconditionally | fails (Finding 2); holds modulo occupancy |
| What it shows | the architecture is right | what the code actually guarantees, and where it leaks |
