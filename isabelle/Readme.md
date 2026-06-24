# Isabelle/HOL Models of the Data Diode

Six Isabelle/HOL theories about the data diode application (issue #13):

1. [`DataDiode.thy`](DataDiode.thy) — an **abstract** inductive-trace model
   (Part I below). It is built mirroring the UPPAAL timed-automata model in
   [`uppaal/DataDiode.xml`](../uppaal/DataDiode.xml);
2. [`DataDiodeImpl.thy`](DataDiodeImpl.thy) — an **implementation-level
   model** derived directly from the original code and system description:
   `ddiode.c`, `include/util.h` and the Microkit SDF `datadiode.system`,
   with the Ethernet drivers (`eth.c`) treated as untrusted adversaries
   (Part II below). This model surfaces real findings that the
   abstract/UPPAAL view hides, including a backpressure channel from the
   inner to the outer side.
3. [`DataDiodeDMA.thy`](DataDiodeDMA.thy) — a **device-DMA model** (Part III
   below) that drops the "drivers are confined to their mapped regions"
   assumption and asks what a bus-mastering NIC can do. It proves that
   confidentiality holds **if and only if** device DMA is confined by an
   IOMMU/SMMU — and exhibits a concrete exfiltration run when it is not.
   This system's SDF configures **no** SMMU, so the gap is real (see the
   "rogue-DMA gap" section below).
4. [`DataDiodeLive.thy`](DataDiodeLive.thy) — **termination, deadlock-freedom
   and liveness** for the `ddiode.c` drain loop (Part IV below). All prior
   theories are *safety*; this one proves the drain loop always halts, the
   handler runs to completion, the system never wedges, and — under fair
   scheduling — the backlog is eventually cleared.
5. [`unity/DataDiodeUNITY.thy`](unity/DataDiodeUNITY.thy) — the same progress
   property restated in **Chandy–Misra UNITY** (`HOL-UNITY`), using the
   library's `leadsTo` (◇, eventually) and `Always` (□, invariant) operators
   instead of the hand-rolled measures of Part IV (Part V below). Separate
   session (parent `HOL-UNITY`).
6. [`EthForward.thy`](EthForward.thy) — an **end-to-end functional-correctness**
   model that finally brings `eth.c` *inside* the model (Part VI below). Where
   Parts II–V treat the drivers as an untrusted adversary, this theory models
   their forwarding path — `handle_rx` and the `INPUT_CH`/`send_frame` handler —
   and proves that a frame received at `eth_outer`'s public NIC is transmitted
   by `eth_inner`'s private NIC with its payload unchanged (modulo the 4-byte
   FCS the NIC strips). The two drivers share one proof via a locale; the diode
   hop is reused verbatim from Part II.

Theories 1–4 and 6 form the `DataDiode` session (parent `HOL`, no AFP deps); the
UNITY theory is a second session `DataDiodeUNITY` (parent `HOL-UNITY`). Check
them with

```bash
isabelle build -d isabelle -v DataDiode DataDiodeUNITY
```

(Isabelle2025. The `DataDiode` session checks in a few seconds; the first
build of `DataDiodeUNITY` also compiles the `HOL-UNITY` image, a one-off of a
few minutes. On macOS the binary lives at
`/Applications/Isabelle2025.app/bin/isabelle`. To browse interactively:
`isabelle jedit -d isabelle isabelle/DataDiode.thy`.)

---

# Statistics

| | Lines | Notes |
|---|---|---|
| `DataDiode.thy` | 478 | abstract model + proofs (Part I) |
| `DataDiodeImpl.thy` | 891 | implementation model + proofs (Part II) |
| `DataDiodeDMA.thy` | 267 | device-DMA model + proofs (Part III) |
| `DataDiodeLive.thy` | 307 | termination / deadlock / liveness (Part IV) |
| `unity/DataDiodeUNITY.thy` | 133 | UNITY `leadsTo`/`Always` reformulation (Part V) |
| `EthForward.thy` | 423 | end-to-end forwarding correctness, `eth.c` in scope (Part VI) |
| **Total proof (`.thy`)** | **2,499** | ~25% of which is blank lines and `text`/`section` documentation |

**Source covered.** The proofs model `ddiode.c` (141 lines — the
`OUTER_OUTPUT_CH` drain loop, ~35 lines, plus init/notified scaffolding and
the commented-out `INNER_INPUT_CH` branch), `include/util.h` (34 lines — the
channel-buffer layout) and `datadiode.system` (136 lines — all PDs, mappings
and channels). For Parts II–V, `eth.c` (583 lines) was *read* to confirm the
buffer protocol and the DMA programming, but is **not** modelled — it is the
untrusted adversary. **Part VI changes that**: it models `eth.c`'s
*forwarding* path — `handle_rx`'s pass-through copy, the `INPUT_CH` handler and
`send_frame`'s ring arithmetic (~120 lines of `eth.c`, both driver roles) — for
a functional-correctness (not confidentiality) property, with the NIC's DMA as
a trusted oracle.

**Verification cost.** Proof *checking* is exact and fast: `isabelle build`
completes in **~2 seconds** (≈6 s CPU) for the five-theory `DataDiode` session
(the UNITY theory adds a one-off `HOL-UNITY` build). Construction
was a handful of build-iterate cycles per theory; the slow (~3 min) failed
builds in the history were an Isabelle/ML stack overflow elaborating one
proof (the witness run in `finding2_backpressure_channel`), not slow
checking.

# Assumptions and trusted base

These are the gap between "the theorems are proved" and "the deployed system
is secure" — roughly in order of how much weight they carry. Items 1–2 are
the trusted seL4 base; items 3–10 are the modelling envelope of these proofs.
Note that the findings below (shared clock page, backpressure channel, the
skip bug, the DMA gap) are all *within* this envelope, so they hold
regardless — the assumptions bound what the proofs could have *missed*, not
what they found.

1. **Capability enforcement is sound** (biggest). The adversary model — each
   driver may touch only the regions/channels the SDF maps to it (`pd_maps`,
   `chans`, the `OuterAct`/`InnerAct` rules) — is only meaningful if the seL4
   kernel actually enforces those capabilities. Not verified here; it is the
   seL4 integrity/functional-correctness proof, taken as a trusted
   dependency.
2. **Kernel memory safety and isolation.** No out-of-bounds access and — see
   Part III / Finding 4 — **no rogue DMA outside mapped regions**. The
   latter is *false* for this system as configured (no SMMU); Part III makes
   the dependency explicit and conditional.
3. **The C→model transcription is faithful, and unverified.** `dd_loop` is a
   hand-translation of the C; nothing mechanically links it to the compiled
   binary (no C semantics / AutoCorres bridge). A mis-transcription would
   mean the proofs are about a different program.
4. **Sequential consistency, atomic activations.** Memory is modelled SC;
   real AArch64 is weakly ordered and `eth.c` does explicit cache
   maintenance around DMA, all abstracted away. A handler activation is one
   transition, with the loop-iteration count a free parameter (the `fuel` in
   `DiodeRun`), which makes every loop prefix — hence coarse preemption —
   reachable, but not instruction-level interleaving.
5. **Microkit single-threaded event model.** The two static indices are
   modelled as plain state with no concurrent re-entry — sound because
   Microkit PDs are single-threaded handlers, but an assumption about the
   execution model.
6. **Loop termination** — *now proved, not assumed* (Part IV). Earlier the
   drain loop carried a `fuel` parameter, leaving termination open. Under
   Microkit's run-to-completion semantics the producer cannot refill the ring
   *during* an activation, so the loop halts in ≤ `BUFFER_MAX` iterations;
   `DataDiodeLive.dd_loop_halts` proves the `fuel` is irrelevant beyond the
   backlog size. The earlier worry ("an adversary refills forever") does not
   apply to a single activation — only to infinitely many activations across
   scheduler time, which is benign.
7. **Data abstraction.** Payloads are `nat ⇒ nat` byte functions and lengths
   are `nat`; the 16-bit width of `data_length`/`flags`, integer overflow,
   and `mycpy` correctness are not modelled (`mycpy` assumed to copy exactly
   `length` bytes). `flags` is assumed to range over {0,1} in the channel
   descriptors, matching `util.h` usage.
8. **Zero-initialised memory** at boot, and standard notification semantics
   (signals coalesce — modelled as a set).
9. **Region disjointness** (Part III): distinct memory regions occupy
   disjoint physical address ranges. True of a sane Microkit allocation;
   stated as the locale assumption `regions_disjoint`.
10. **Storage channels only.** Finding 1 catches the shared `eth_clk` page as
    a *storage* channel; **timing** and other side channels (cache,
    contention, the GPT) are out of scope.

---

# Part I: the abstract model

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
   lemmas `high_invisible` and `low_sim`).

4. **Liveness sanity checks** — `ext_packet_reaches_internal` and
   `attacker_observes_replies` exhibit concrete traces showing the diode does
   forward external packets inward and the outer driver does answer requests,
   so the secrecy theorems are not vacuous.

## Comparison with the UPPAAL model

Since the abstract model mirrors the five UPPAAL templates (see *The model*
above), the two verifications of *this example* can be compared head to head:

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
  abstract model of Part I has no backpressure, which is exactly why its
  full-noninterference theorem cannot transfer to the implementation.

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

## Trusted dependencies and the rogue-DMA gap (Finding 4)

Every theorem in Part II is stated against an adversary that is **confined to
the memory regions and channels the SDF maps to it** — in the model, an
`OuterAct` step may rewrite only `outer_out`/`outer_rest`/`clk`. That
confinement is **assumed**, not proved here; it is discharged by the seL4
kernel's capability enforcement, which is a trusted dependency (the seL4
functional-correctness/integrity proofs, not re-done here).

That assumption has a sharp limitation that is easy to miss: **it covers only
CPU-issued memory accesses, which go through the MMU. Device DMA bypasses the
MMU and the capability system entirely.** A bus-mastering device accesses
*physical* memory using whatever address its driver programmed into it; the
page tables are not consulted. The only thing that can confine a device's DMA
is an IOMMU (the **SMMU** on ARM), and only if the kernel configures and
enforces it. Per the seL4 documentation, a DMA-capable device that is not
behind a configured IOMMU is **part of the trusted computing base** — it can
violate isolation, and the kernel correctness proof does not cover it.

**This applies directly to the data diode, and the gap is real for this
system as configured:**

- The SDF configures **no SMMU**: `grep -i smmu datadiode.system` is empty;
  there is no SMMU PD, region, or stream-ID binding.
- The drivers are handed the **physical** addresses of their buffers
  (`region_paddr` → `ring_buffer_paddr`, `packet_buffer_paddr`) and program
  them straight into the i.MX8 Ethernet controller's DMA engine:
  `eth.c` does `eth->erdsr = ring_buffer_paddr` and
  `rbd[i].addr = packet_buffer_paddr + …`. Those `addr` fields are physical
  addresses the NIC reads/writes — and they are just values the driver writes.

The threat: `eth_outer` is the **externally-facing, untrusted** driver and it
owns a DMA-capable NIC (`eth0`). A compromised `eth_outer` can program the
NIC's descriptors with the physical address of the internal packet buffer (or
scan physical RAM to find it) and have the NIC **DMA-read internal memory and
transmit it out the external port** — bypassing the diode completely. The
`ddiode` PD never sees this traffic, so Theorems 1–5 are simply about the
wrong channel in that scenario.

So the answer to "no rogue DMA writing outside mapped regions — is it true?"
is **no, not for this system**: it holds only if an SMMU confines the NICs,
which this SDF does not set up. Part III makes this precise.

*Recommendation, in priority order:* (1) configure the SMMU to confine each
NIC to its own buffer/ring regions — this is the load-bearing fix, without
which `ddiode.c`'s correctness does not imply the diode property; (2) if the
platform/Microkit build cannot drive the SMMU, then `eth_outer` and the
`eth0` device are inside the confidentiality TCB, which largely defeats the
diode and must be documented as a known limitation.

---

# Part III: the device-DMA model

[`DataDiodeDMA.thy`](DataDiodeDMA.thy) drops the confinement assumption of
Part II and models device DMA against flat physical memory, parameterised by a
confinement predicate `C :: pd ⇒ addr ⇒ bool` (the IOMMU policy). It is small
and self-contained, written as a locale `dma_model` over an abstract,
injective region-to-address layout `addr_of` (the documented assumption:
Microkit allocates distinct regions at disjoint physical ranges). A
distinguished `secret` value lives in the internal packet buffer; the
attacker's view is the set of values the external NIC has transmitted
(`wire`).

Two transitions: the inner side stores `secret` into an internal address, and
the outer NIC DMA-reads an address `a` **if `C EthOuter a` permits** and puts
the value on the wire. The results:

- **`smmu_prevents_exfiltration`** — under the enforced policy
  `smmu_confine` (a NIC may DMA only addresses in regions the SDF maps to its
  PD), no reachable state ever has `secret ∈ wire`. Confidentiality holds.
  The proof rests on `sides_disjoint`: the outer-side addresses and the
  internal packet buffer are disjoint, which follows from region disjointness
  and the SDF fact `PacketBufferInner ∉ pd_maps EthOuter`.
- **`no_smmu_allows_exfiltration`** — under the unconstrained policy
  `λ_ _. True` (no SMMU), there is a concrete two-step run that ends with
  `secret ∈ wire`. Exfiltration succeeds.
- **`exfiltration_iff_unconfined`** — the two together: the diode's
  confidentiality is equivalent to DMA being confined. This turns the prose
  caveat above into a machine-checked conditional.

The model is deliberately minimal — it captures only the DMA read/transmit
path, because that is the whole question. It says nothing about *timing* or
other side channels, which remain out of scope (as does the abstraction of
physical memory as a flat address space with disjoint regions).

---

# Part IV: termination, deadlock-freedom and liveness

Parts I–III prove **safety** properties (nothing bad happens). They say
nothing about **progress** (something good eventually happens). Liveness is
genuinely harder — it quantifies over infinite executions and usually needs
fairness assumptions and a well-founded ranking argument; plain HOL has no
temporal operators, so all the machinery is explicit.

[`DataDiodeLive.thy`](DataDiodeLive.thy) does the finitary core of it directly
on the `ddiode.c` drain loop, exploiting the key fact about Microkit:
**handlers are run-to-completion**, so while `ddiode` is draining
`outer_output`, the producer `eth_outer` cannot refill it (single core, no
preemption by another PD). The receive ring is therefore finite and not
refilled *during* an activation, and each productive iteration clears exactly
one source slot. The measure is `occ s` = the number of occupied source slots
(≤ `BUFFER_MAX`).

| Theorem | What it says |
|---|---|
| `dd_loop_halts` | The drain loop reaches a fixed point after ≤ `occ s` iterations; more scheduler-granted fuel changes nothing. **The C `for(;;)` loop always terminates.** |
| `diode_handler_terminates` | Hence a diode activation runs to completion: for any fuel `f ≥ occ`, it yields the same terminal state. The handler neither blocks nor diverges. |
| `no_global_deadlock` | Every reachable state has an enabled transition — no protection-domain handler ever blocks mid-execution, so the system never wedges (no circular wait). |
| `productive_progress` | An activation with work at the read head and room at the write head **strictly reduces** the backlog — no livelock. |
| `bounded_rounds` | Under fair scheduling (the inner driver keeps the destination drained, so every round is productive) the backlog reaches **zero in finitely many rounds** — every packet is eventually delivered. |

**Why liveness is only conditional.** `bounded_rounds` assumes each round
strictly decreases the backlog, which `productive_progress` supplies *only
when the destination has room*. If the destination is full, a round makes no
progress — that is exactly the backpressure/skip path of Findings 2–3. So
unconditional liveness is **false** for the current code, and becomes true
only with the drop-on-full fix or a fair inner driver. The proof structure
makes that dependency explicit rather than hiding it.

This also corrects an over-abstraction in Part II: there the loop carried a
`fuel` parameter and termination was merely assumed. It is now a theorem.
"Non-termination" was an artifact of unbounded fuel; it never reflected the
run-to-completion execution model.

**Caveat — preemption.** `dd_loop_halts` is run-to-completion *within one
budget slice*. Under the seL4 MCS scheduler a handler can be preempted on
budget exhaustion, during which the producer (priority 99) can refill
`outer_output` while `ddiode` (priority 100) is descheduled. That does not
threaten termination of a slice (`dd_loop_halts` is a fact about the loop
function) or deadlock-freedom, but it means system-wide eventual delivery
becomes a *rate* condition — the diode's per-period budget must drain at least
the worst-case fill. That is a property of the scheduler, not of `ddiode.c`,
and is **not** modelled here; it surfaces as the fairness hypothesis of
`bounded_rounds` (and of Part V's `leadsTo`). See challenge C2 under
"Challenges, critiques, and responses" below.

---

# Part V: the progress property in UNITY (a mature library)

[`unity/DataDiodeUNITY.thy`](unity/DataDiodeUNITY.thy) restates Part IV's
progress result in Chandy–Misra **UNITY** (`HOL-UNITY`, Paulson), which
provides the temporal operators Part IV hand-rolled:

- `leadsTo` (written ↦) — the **eventually** operator (◇), built on UNITY's
  weak-fairness assumption that every action runs infinitely often;
- `Always` — the **invariant** operator (□).

The system is abstracted to its backlog (a single `nat`, the `occ` measure of
Part IV), with two actions: `drain` (the diode forwards one packet) and `fill`
(the producer enqueues one).

| Theorem | Operator | Meaning |
|---|---|---|
| `diode_drains` | `leadsTo` (◇) | With only the diode acting, from any state the backlog `UNIV leadsTo {0}` — eventually fully drained. Discharged by UNITY weak fairness via well-founded measure induction. |
| `diode_bounded` | `Always` (□) | The backlog is always within its initial bound — an invariant. |
| `env_not_stable_empty` | (counterexample) | Once `fill` is also live, `{0}` is not even `stable`: the producer's `0 → 1` step escapes it. So eventual drainage is unattainable without bounding the producer. |

The third theorem is the honest punchline: in UNITY's own fairness model,
liveness holds for the diode alone but fails the moment the producer is also
scheduled fairly — which is exactly the scheduler/rate dependency from Part IV,
now a *visible hypothesis* rather than a caveat. The library buys the language
(◇, □) and the fairness plumbing; it does not remove the obligation that the
scheduler let the diode outpace the producer.

# Part VI: end-to-end forwarding correctness (`eth.c` in scope)

[`EthForward.thy`](EthForward.thy) answers a question Parts II–V deliberately
set aside: *does the diode actually forward traffic correctly, end to end?*
Those parts proved **confidentiality** with the drivers untrusted; correctness
of the forwarding itself needs the drivers **in** the model. So this theory
models `eth.c`'s forwarding path and proves a **functional-correctness**
property:

> a frame received at `eth_outer`'s public NIC is transmitted by `eth_inner`'s
> private NIC with its payload unchanged — the first `length − 4` bytes
> (the receiving NIC strips the 4-byte FCS) are copied through verbatim.

## The data path (three protection domains)

Read off `eth.c` and `datadiode.system`:

1. **`eth_outer.handle_rx`** (NIC IRQ): a `pass_through` frame in the receive
   ring is copied into the channel buffer `eth_outer_output` with
   `data_length := rbd[i].data_length − 4`, flagged ready, diode notified.
2. **`ddiode`** (`OUTER_OUTPUT_CH`): drains `eth_outer_output` into
   `eth_inner_input` verbatim — reused **unchanged** from Part II
   (`diode_forwards_verbatim`, repackaged as `diode_delivers`).
3. **`eth_inner`** (`INPUT_CH`): drains `eth_inner_input`, each ready slot
   handed to `send_frame`, which copies the payload verbatim into the transmit
   ring and kicks the DMA.

## What is shared, and why that is the point

The two driver handlers (`handle_rx`'s forward branch and the
`INPUT_CH`/`send_frame` loop) have the *same shape*: walk a source ring; for
each ready source slot whose destination is free, copy the payload and advance
both indices; on a full destination, drop the frame (the "no space in channel
buffer" / "ran out of tx buffers" paths). That shape is captured **once** in a
locale `ring_forwarder`, parameterised by the per-role *ready*/*full*
predicates, the length map (`λn. n−4` for the FCS-stripping outer hop, identity
for the inner hop), and the slot constructors. Its lemma `gloop_forwards` — every
destination slot the loop writes is a payload-prefix copy of some source slot
that was ready — is proved one time and **interpreted twice**:

| PD | interpretation | source → dest | length map |
|---|---|---|---|
| `eth_outer` | `outer.gloop` | receive ring → `eth_outer_output` | `λn. n − 4` (FCS) |
| `eth_inner` | `inner.gloop` | `eth_inner_input` → transmit ring | identity |

| Theorem | Meaning |
|---|---|
| `eth_outer_forwards` | every `eth_outer_output` slot the handler writes carries the first `len−4` bytes of a frame the public NIC delivered |
| `diode_delivers` | the diode hop is verbatim (reused from Part II) |
| `eth_inner_forwards` | every transmit slot the handler writes carries, verbatim, the payload of a channel slot the diode flagged |
| `end_to_end_forwarding` | the three hops compose: `delivers rx ch (len−4)` ∘ `delivers ch inn (len ch)` ∘ `delivers inn tx (len inn)` ⟹ `delivers rx tx (len−4)` |
| `pipeline_forwarding` | the same on the actual three models, with the SDF wiring and two per-buffer freshness side-conditions made explicit, threading the three slot witnesses by hand |

## The point of the baseline

The property is *shallow* — "the bytes are copied unchanged" — yet a faithful
raw-Isabelle proof still costs: three hand-written state machines, a locale
engineered to share the drain-loop proof across the two structurally identical
drivers, and a hand-threaded composition (`pipeline_forwarding`) that names the
three slot witnesses (`p` on the public NIC, `jc` in the channel, `ji` in the
inner input) and the two freshness conditions explicitly. This is the
raw-Isabelle cost that the Fiducia **Duet** pipeline targets: from a single
CoreFi description of `eth.c`'s channel behaviour, both driver models *and*
their composition come by construction, and a payload-preservation property of
this shape is exactly what a data-independence / view-type argument discharges
structurally. Part VI is the "before" picture for that comparison.

**Boundary.** Only the *forwarding* path of `eth.c` is modelled; the protocol
machinery (ARP/ICMP reply construction, checksums) and the hardware MMIO/DMA
that [`cparser/README.md`](cparser/README.md) shows is un-auto-formalisable
remain out of scope. The NIC's DMA is here a **trusted oracle** (it produces
receive-ring contents, consumes transmit-ring contents); contrast Part III,
where the same DMA is the adversary.

# Challenges, critiques, and responses

A recurring theme across Parts I–VI: **what is grounded in the C + SDF, and
what comes from outside them.** The models verify `ddiode.c` and the SDF, but
several load-bearing facts live *below the surface text*. Each challenge below
is paired with our response: ✅ addressed (with a pointer to the proof), 🟡
partial, or ⬜ open.

### C1 — Code-to-model correspondence 🟡 demonstrated end-to-end
`dd_loop` and the `step` relation are a *manual* hand-translation of
`ddiode.c`; nothing mechanically links them to the compiled binary, so a
mis-transcription would make the proofs about a different program.
**Response:** the closing tooling exists, is from the same lineage as the
kernel we already trust, and **we ran the whole pipeline** — see
[`cparser/`](cparser/). From the drain loop, *tools* produced: a
deeply-embedded **Simpl** program with `Guard ArrayBounds` checks and an
auto-derived frame spec (`diode_drain_modifies`) — seL4 **C parser**; then a
**monadic-HOL** model (`diode_drain'`) plus the machine-checked correspondence
`diode_drain'_ac_corres` — **AutoCorres**, whose abstraction is itself proved.
On that generated model we then **proved a property by hand** in three tactic
lines: `diode_index_bounds` — the ring indices stay `< BUFFER_MAX`, i.e.
spatial memory safety (the auto-inserted guards never fail). So the C→logic
→refinement spine is automatic; only the C-subset rendering, the property
statement, and a short proof are manual. The generated artifacts and the full
auto/manual workflow table are in [`cparser/`](cparser/). Confirmed limits:
(a) **version pinning** — l4v on Isabelle2025 needed MLton plus small
`$L4V_ARCH`/ROOT patches; (b) **C subset / rendering** — buffers as arrays, a
`while`-flag loop equivalent to `for(;;){break}` (Finding 3 still visible). On
**`eth.c`**: it is *not* auto-formalisable — as written it fails `install_C_file`
(inline asm), and its asm/MMIO/DMA parts have no C semantics for any tool to
translate; they need a hand-built trusted hardware model (the C4/C6/C7
boundary). This is a *boundary*, not a complexity, problem, and it coincides
with the trust boundary — `eth.c` is the untrusted adversary by design, so its
being un-auto-formalisable costs the confidentiality argument nothing (details
in [`cparser/README.md`](cparser/README.md)). So C1 *shrinks* to trusting the
parser + its C-subset semantics + the SDF mapping, with a rendering redone per
component — see *Reusability* below.

### C2 — Scheduling, preemption, budget 🟡 partial
Whether a handler runs to completion or is preempted on budget exhaustion is
MCS scheduler behaviour, not in the C or SDF surface. On preemption the
producer (priority 99) can refill while `ddiode` (priority 100) is descheduled.
**Response:** *safety* is robust — Parts I–III quantify over arbitrary
interleavings, and the `fuel` parameter models partial/preempted runs.
*Liveness* bottoms out in a scheduler **rate** condition (per-period budget ≥
worst-case fill), which is not `ddiode.c`'s property; it surfaces as the
fairness hypothesis of `bounded_rounds` (Part IV) and `diode_drains` (Part V).
A scheduler/budget model is the open extension (Part IV's "task 1").

### C3 — SDF parser defaults ⬜ open
`ddiode` has no `budget`/`period` in `datadiode.system`; the Microkit tool
supplies defaults, so even the "surface" SDF underdetermines the system.
**Response:** documented, not resolved — schedulability reasoning (C2) needs
values the source text does not show; they would have to be pinned explicitly.

### C4 — Hardware / device DMA ✅ addressed
Device DMA bypasses the MMU and the capability system; it is constrained only
by an IOMMU/SMMU, which this SDF does not configure.
**Response:** [`DataDiodeDMA.thy`](DataDiodeDMA.thy) (Part III) proves
confidentiality holds **iff** DMA is confined, and exhibits the exfiltration
run when it is not. The dependency is now a checked theorem, not a caveat.

### C5 — Liveness checking ✅ addressed
Parts I–III are *safety*; liveness needs temporal operators that plain HOL
lacks.
**Response:** [`unity/DataDiodeUNITY.thy`](unity/DataDiodeUNITY.thy) (Part V)
uses the `HOL-UNITY` library — `leadsTo` (LTL ◇, "eventually") and `Always`
(LTL □, "invariant") — to prove the backlog is eventually drained
(`diode_drains`) and always bounded (`diode_bounded`), with UNITY's weak
fairness doing the work. The bespoke version is [`DataDiodeLive.thy`](DataDiodeLive.thy)
(Part IV). So liveness *is* checkable here, via a mature LTL-style temporal
library.

### C6 — Timed behaviour ⬜ open
UPPAAL reasons over *clocks* and TCTL; our models are **untimed** — we
abstracted away the GPT and all timing (assumption #4). So we cannot currently
state or check real-time properties (e.g. bounded forwarding latency).
**Response:** open, and there is *no ready-to-use clock/TCTL support in this
Isabelle install* — nothing timed ships in the distribution. The AFP has
Wimmer's `Timed_Automata` and the verified executable model checker `Munta`
(zone/DBM clock abstraction, reachability and some liveness), and `MITL` for
timed temporal logic — but they are not installed here, and even there full
**TCTL** with a push-button tactic comparable to UPPAAL is not turnkey.
Closing this would mean integrating the AFP timed-automata stack or building a
clock model — a substantial undertaking, and the cleanest place where UPPAAL
remains complementary rather than subsumed.

### C7 — Concurrency 🟡 partial
The system is modelled as **atomic interleaved steps** (the `step`/`run`
relation; same style as UNITY in Part V). This is a genuine concurrency model
— arbitrary interleaving of the diode, the drivers, and the networks — but a
*coarse* one: transitions are atomic, so it does not capture data races
*within* a handler or true sub-instruction interleaving (assumption #4), and
the platform is single-core (no genuine parallelism).
**Response:** adequate for the safety / information-flow results, which only
need interleaving, not atomicity-breaking. For finer-grained or compositional
concurrency the distribution already has the tools — `HOL-UNITY` (interleaving
+ fairness, used in Part V) and `HOL-Hoare_Parallel` (Owicki–Gries and
rely–guarantee) — and the AFP adds CSP and concurrent separation logics. We
have not needed them; sub-step/multicore concurrency is an open extension if
the threat model demands it.

### C8 — Trusted seL4/Microkit base ⬜ assumed
Capability enforcement, kernel memory safety, sequential consistency,
zero-initialised memory and notification semantics (assumptions 1–8 above).
**Response:** trusted dependency — discharged by the seL4 proofs, not
re-derived here.

So the boundary is: *the C control/data flow and the SDF access-control matrix
are in scope (C4, C5 addressed); the scheduler, toolchain defaults, the
compilation step, timing, and fine-grained/parallel concurrency are not
(C1–C3, C6, C7).* The findings all sit inside this boundary, so they hold; the
boundary marks what the proofs cannot have caught.

**Reusability.** Each application needs its own models, but not from zero. The
*reusable* parts are the method and scaffolding: the inductive-trace style
(Part I), the untrusted-driver / SDF-mapping adversary pattern (Part II), the
IOMMU-conditional confidentiality template (Part III), and the UNITY progress
template (Part V) all transfer to any Microkit information-flow component —
only the per-application transition relation (the C control flow) and the SDF
mapping table change. The *non-reusable* part is exactly **C1**: the manual
code-to-model transcription must be redone and re-audited for each new
component. A verified C front-end would amortise that across applications;
without one, the transcription cost recurs every time.

## Comparison of the Isabelle models

| | `DataDiode` (abstract) | `DataDiodeImpl` (implementation) | `DataDiodeDMA` (device DMA) | `DataDiodeLive` / `…UNITY` (progress) | `EthForward` (forwarding) |
|---|---|---|---|---|---|
| Source of truth | UPPAAL model | `ddiode.c` + `datadiode.system` | `datadiode.system` + seL4 DMA model | `ddiode.c` loop (abstracted to backlog) | `eth.c` forward path + `ddiode.c` + SDF |
| Buffers | one-slot `pkt option` | 1024-slot rings, `{len, flags, bytes}` | flat physical memory | backlog count (`nat`) | NIC rings + channel rings, `{len, flags, bytes}` |
| Drivers | benign, fixed protocol | adversarial, confined to mappings | adversarial, DMA confined only by `C` | drain vs. fill actions | **modelled** (forwarding path) |
| Kind of property | safety | safety | safety | **liveness / termination** | **functional correctness** |
| Headline | secrecy holds for all traces | confidentiality holds (modulo occupancy) | confidentiality **iff** DMA confined | loop halts; ◇-drained **iff** producer bounded | payload delivered verbatim (minus FCS) end-to-end |
| Trusted base | whole model | `ddiode.c` + SDF + capabilities | `ddiode.c` + SDF + **SMMU** | + **scheduler fairness/rate** | `eth.c` + `ddiode.c` + SDF + **NIC/DMA oracle** |
