# From C to a proved property — the automated path (challenge C1)

A working, end-to-end trial of the **seL4 / Trustworthy-Systems** verification
front-end on the data-diode drain loop: C source → a machine-checked safety
property, with the C→logic steps done by *tools*, not by hand.

- [`ddiode_min.c`](ddiode_min.c) — the drain loop (a parser-friendly rendering
  of `ddiode.c`'s `OUTER_OUTPUT_CH` handler; see *Caveats*).
- [`DdiodeCParse.thy`](DdiodeCParse.thy) — runs just the **C parser**.
- [`DdiodeACProof.thy`](DdiodeACProof.thy) — runs the parser **and AutoCorres**,
  then **proves a property** on the generated monadic model.
- [`generated-model.txt`](generated-model.txt) — the artifacts the tools
  produced: the Simpl body, the AutoCorres monadic function, and the
  `ac_corres` correspondence theorem.

## The pipeline, step by step (✅ automatic / ✋ manual)

| # | Step | Tool / command | Output | Auto? |
|---|------|----------------|--------|-------|
| 1 | Render the C in the supported subset | (by hand) | `ddiode_min.c` | ✋ manual |
| 2 | Parse C into deeply-embedded **Simpl** over a typed heap | `install_C_file` (C parser) | `diode_drain_body_def`, with `Guard ArrayBounds` on every access, and an auto-derived `diode_drain_modifies` frame spec | ✅ automatic |
| 3 | Abstract Simpl into **monadic HOL** | `autocorres` | `diode_drain'_def` (a `whileLoop` in the nondet state monad) | ✅ automatic |
| 4 | **Refinement proof** linking monad ↔ Simpl ↔ C | `autocorres` (emitted) | `diode_drain'_ac_corres` | ✅ automatic |
| 5 | State the property | (by hand) | `diode_index_bounds` | ✋ manual |
| 6 | Prove it on `diode_drain'` | `whileLoop_add_inv` + `wp` + `unat_arith` (3 lines) | machine-checked theorem | ✋ manual |
| 7 | Transfer the property to the C `Call` | compose with `ac_corres` | (standard; not done here) | ✋ manual |

So the **C → logic → refinement** spine (steps 2–4) is fully automatic; the
human writes the C-subset rendering (1), the specification (5), and a short
proof script (6). For this loop step 6 is literally:

```isabelle
unfolding diode_drain'_def
apply (subst whileLoop_add_inv
    [where I="\<lambda>_ s. outer_output_index_'' s < 0x400 \<and> inner_input_index_'' s < 0x400"
       and M="\<lambda>_. (0::nat)"])
by (wp; clarsimp simp: word_less_nat_alt; unat_arith)
```

## The property we proved

`diode_index_bounds`: the two ring indices stay `< BUFFER_MAX` (0x400 = 1024)
across the whole loop. That is exactly the invariant the parser's
automatically-inserted `Guard ArrayBounds` checks need, i.e. **spatial memory
safety** of the drain loop — proved on the *generated* model, not a hand
transcription. (A natural next property, mirroring Part II's confidentiality,
is that the loop only ever clears flags on `outer_output` and so preserves all
outer-side payloads; the index-bounds property is the cleanest first
demonstration of the path.)

## Reproducing (macOS, Apple Silicon, Isabelle2025)

1. `brew install mlton` (to generate the parser's lexer/grammar tables).
2. Sparse-clone l4v and generate the StrictC tables:
   ```bash
   git clone --depth 1 --filter=blob:none --sparse https://github.com/seL4/l4v.git
   cd l4v && git sparse-checkout set tools/c-parser tools/autocorres lib misc
   ( cd tools/c-parser && L4V_ARCH=ARM make SML_COMPILER=mlton \
       StrictC.lex.sml StrictC.grm.sml StrictC.grm.sig )
   ```
3. **Patches for Isabelle2025** (l4v master targets a different Isabelle):
   - in `tools/c-parser/ROOT` and `tools/c-parser/CProof.thy`, replace
     `$L4V_ARCH` with `ARM` (Isabelle2025 no longer expands env vars in
     `directories`/`ML_file` paths);
   - in `tools/autocorres/ROOT`, drop the `AutoCorresSEL4` test session (it
     needs sessions we did not check out).
4. Build and run (the `-d` list registers the l4v lib sessions):
   ```bash
   L4V_ARCH=ARM isabelle build \
     -d l4v/lib/Word_Lib -d l4v/lib/ML_Utils -d l4v/lib/Basics \
     -d l4v/lib/Eisbach_Tools -d l4v/lib/Monads \
     -d l4v/tools/c-parser -d l4v/tools/autocorres -d . DdiodeACProof
   ```

## Caveats (what keeps C1 from fully vanishing)

- **Version pinning.** l4v/AutoCorres track specific Isabelle revisions; running
  them on Isabelle2025 needed MLton plus the small patches above. The "AutoCorres
  lags current Isabelle" caveat, concretely.
- **C subset / rendering.** The channel buffers are modelled as arrays (as in
  `util.h`), not the original `(void*)(uintptr_t)(VADDR + SIZE*idx)` arithmetic,
  which the typed-heap parser cannot interpret; and the loop uses a `running`
  flag (a `while` with structured exit) equivalent to `for(;;){ …; break; }`, so
  the same file flows through both tools. `eth.c` (inline asm, volatile MMIO) is
  out of scope — but it is the untrusted adversary anyway. Control flow and the
  flag protocol, including Finding 3 (skip-without-clear on a full destination),
  are preserved in the generated model.
- **Trusted residue.** After this, the trust shrinks to: the C parser + its
  C-subset semantics, the parser-friendly rendering (per component), and the SDF
  mapping. AutoCorres's abstraction (step 4) is *itself proved*, so it adds no
  trust.

This is the AutoCorres extension of the [original C-parser-only
trial](#) and turns C1 from "open" into "demonstrated": a property of
`ddiode.c`'s logic, proved on a tool-generated model that is mechanically tied
back to the C.

## Can `eth.c` be auto-formalised? No — and why that's a boundary, not a limit

`ddiode.c` goes through this pipeline; **`eth.c` cannot, and not because its
logic is too complex.** As written it will not even pass `install_C_file`: the
inline assembly (`asm volatile("mrs %0, cntpct_el0")`, `isb sy`) is not C, and
the parser accepts only StrictC. The deeper reason is that several parts of
`eth.c` **have no C semantics for any tool to translate**:

- inline assembly (the cycle counter);
- volatile **MMIO** with hardware side effects (`eth->rdar = (1<<24)` kicks the
  DMA engine, `eth->eir` clears interrupts);
- **DMA**: the NIC asynchronously reads/writes the descriptor rings and packet
  buffers — a concurrent agent, not sequential C;
- seL4 cache-maintenance syscalls whose coherence semantics matter for the DMA.

These are *inherently* outside automatic C→HOL translation; they require a
hand-built, **trusted** hardware/DMA/concurrency model (the same boundary as
challenges C4, C6, C7). The remaining pure-C parts of `eth.c` (ARP/IPv4/ICMP
dispatch, checksums, ring arithmetic, the copy) *are* auto-formalisable — but
only after that hardware is manually excised or axiomatised, and with extra
proof work for the packet type-punning.

So: **`eth.c` as a whole is not auto-formalisable** — a *boundary* problem
(parts aren't C), not a complexity one. And that boundary coincides with the
trust boundary: `eth.c` is the untrusted adversary by design, so its being
un-auto-formalisable costs the confidentiality argument nothing. The
high-value direction is not verifying the driver but tightening the *adversary
/ hardware model* it runs against (the SMMU/DMA model of C4, a device model for
the shared `eth_clk` of Finding 1).
