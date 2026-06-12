# C-parser trial (challenge C1)

A concrete trial of the **seL4 / Trustworthy-Systems C-to-Isabelle parser** on
the data-diode drain loop, to test whether C1 ("the code-to-model
correspondence is a manual, unverified hand-translation") can be closed by an
automatic front-end from the same lineage as the kernel.

**Outcome: it works.** The parser turns the drain loop into a deeply-embedded
**Simpl** program and *automatically* derives a frame specification — no hand
transcription. The generated model is in [`generated-model.txt`](generated-model.txt);
the source it was produced from is [`ddiode_min.c`](ddiode_min.c) and the
driver theory is [`DdiodeCParse.thy`](DdiodeCParse.thy).

## What was produced

From the ~25-line `diode_drain` C function, `install_C_file` generated (among
others) `diode_drain_body_def` — the Simpl loop — and `diode_drain_modifies`.
Highlights (full text in `generated-model.txt`):

- the `for(;;)` → `WHILE 1 ≠ 0 DO … OD`;
- both early exits → `cbreak` (source-empty, and the destination-full case);
- the index wrap at `0x400` (= 1024 = `BUFFER_MAX`);
- the external calls preserved: `CALL copy_payload_'proc(…)`, `CALL microkit_notify_'proc(2)`;
- the source-flag clear emitted **after** the destination-full `cbreak` —
  i.e. Finding 3 (skip-without-clear) is faithfully present in the parsed model;
- an automatic `Guard ArrayBounds ⦃… < 0x400⦄` on **every** array access —
  memory-safety side-conditions the parser inserts for free;
- `diode_drain_modifies`: *"may only modify globals … in [inner_input,
  inner_input_index, outer_output, outer_output_index]"* — a frame spec derived
  automatically (our hand model had to assert this).

## Reproducing

Not wired into the main `DataDiode` session — it depends on the external l4v
C-parser session. Steps used (macOS, Apple Silicon, Isabelle2025):

1. `brew install mlton` (to generate the parser's lexer/grammar tables).
2. Sparse-clone l4v and generate the StrictC tables:
   ```bash
   git clone --depth 1 --filter=blob:none --sparse https://github.com/seL4/l4v.git
   cd l4v && git sparse-checkout set tools/c-parser lib misc
   ( cd tools/c-parser && L4V_ARCH=ARM make SML_COMPILER=mlton \
       StrictC.lex.sml StrictC.grm.sml StrictC.grm.sig )
   ```
3. **Two one-line patches** for Isabelle2025 (l4v master targets a slightly
   different Isabelle): in `tools/c-parser/ROOT` and `tools/c-parser/CProof.thy`,
   replace `$L4V_ARCH` with `ARM` — Isabelle2025 no longer expands environment
   variables inside `directories`/`ML_file` paths.
4. Build and run:
   ```bash
   L4V_ARCH=ARM isabelle build \
     -d l4v/lib/Word_Lib -d l4v/lib/ML_Utils -d l4v/lib/Basics \
     -d l4v/tools/c-parser -d . DdiodeCParse
   ```

## What this means for C1

The closing tooling is real and runnable. Two honest caveats, both seen here:

- **Version pinning.** l4v/AutoCorres track specific Isabelle revisions; it took
  MLton plus two small `$L4V_ARCH`-expansion patches to run against Isabelle2025.
  This is the "version-pinned, lagging" caveat, concretely.
- **C subset.** `ddiode_min.c` is a *parser-friendly rendering*: the channel
  buffers are modelled as arrays (as in `util.h`) rather than the original
  `(void*)(uintptr_t)(VADDR + SIZE*idx)` integer-to-pointer arithmetic, which
  the typed-heap parser does not give semantics to. `eth.c` (inline asm,
  volatile MMIO) is out of scope entirely — but it is the untrusted adversary
  anyway. The control flow and flag protocol are preserved verbatim.

So C1 *shrinks* to: trust the parser + its C-subset semantics, redo the
parser-friendly rendering per component, and keep the SDF mapping and the
untrusted drivers as before — much smaller than trusting a whole hand model.
The natural next step (not done here) is **AutoCorres**, which would abstract
this Simpl into monadic HOL *with a machine-checked refinement proof*, and then
proving our `dd_loop` refines the abstracted function.
