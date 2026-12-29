# Erdős 193: checking the affine statement against the coordinate proofs

**Proof revision:** [`0bf76a07978516a152680611f32f5b3fd76df61a`](https://github.com/q5m-ai/erdos-193/tree/0bf76a07978516a152680611f32f5b3fd76df61a/formal/Hilbert193). This record and the adjacent checker inputs are later than that revision. They are not inputs to the proof.

[Problem 193](https://www.erdosproblems.com/193) asks whether every infinite finite-step lattice walk in dimension three contains three collinear points. See also Gerver and Ramsey, [pp. 357, 363](https://msp.org/pjm/1979/83-2/pjm-v83-n2-p08-s.pdf), and Cambie and Kalviainen, [Theorem 1, pp. 1–2](https://arxiv.org/pdf/2609.01766v1). The answer is **no**. The [Formal Conjectures reference](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/193.lean#L39-L71) uses three *distinct points* and infinite *integer range*. [Independent.lean](Independent.lean) checks the two final theorems against those quantifiers with all project predicates expanded. It imports the actual proof, not the conjecture library.

## Why the old theorem suffices

The [Hilbert release](https://github.com/q5m-ai/erdos-193/releases/tag/v1.0.0) and [Gaussian simplification](https://github.com/q5m-ai/erdos-193/pull/34) have different witnesses but **the same conclusion** `Hilbert193.erdos193_unconditional`. The [later conversion](../formal/Hilbert193/Hilbert193/Erdos193.lean) takes exactly this proposition as its sole mathematical input. It doesn't strengthen the old witness or change the construction.

1. `Point3.coords` is injective and sends `displacement p q` to `q.coords - p.coords`. Image the fixed finite menu under that map.
2. If indices `i < j` gave the same point, the triple `i,j,j+1` would satisfy both equations with zero first chord. Thus even the abstract old conclusion forces injectivity and infinite range. Strict height is a second proof for the [explicit Gaussian walk](../formal/Hilbert193/Hilbert193/Walk.lean).
3. Three distinct cast range points give three distinct indices. Sort those indices; the three-point set has not changed. Mathlib's `collinear_iff_of_mem` with origin at the middle point makes both chords multiples of one vector. Their height minors vanish in the field and hence in the integers. This contradicts the old conclusion. The final theorems require no extra hypothesis.
4. The [affine bridge](../formal/Hilbert193/Hilbert193/Affine.lean) also proves the reverse implication when the first height gap is nonzero, in particular on this walk. Without that hypothesis, `(0,0,0),(1,0,0),(0,1,0)` pass both equations but are not collinear. The unconditional forward implication, **not** that invalid global equivalence, is what the disproof needs.

The reference's `erdos_193` and `Hilbert193.erdos_193` use rational affine collinearity. `Hilbert193.erdos_193_real` changes just the field of the embedding and line. The same witness works for both. Neither a two-dimensional theorem nor optimality of the number of steps is asserted.

## What was checked on 2026-12-29 (UTC)

Local, AI-assisted checks, not a claim of external human review. All three tracked source trees were clean at entry and unchanged at exit. A non-root, network-disabled Linux container mounted the source and prepared dependencies read-only, with separate build and audit outputs. Lean `v4.33.0` (`d8b18978322de05a8f3dba51ef03cf5461676c17`), Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`, and all eight other manifest revisions were checked. Cached dependency artifacts were used, not precompiled project proofs.

- The proof revision built from clean project sources. Explicit module/source checks and `#check`, `#print`, `#print axioms` covered all 16 new public theorems, the historical endpoint and both independent expansions. The separate [axiom audit](../formal/Hilbert193/Hilbert193/AxiomAudit.lean) also reports three earlier lemmas. `Point3.coords_injective` and `coords_injective_of_no_three` use only `propext`; all other audited theorems use exactly `[propext, Classical.choice, Quot.sound]`. No additional axiom or native decision procedure was required. There were non-fatal header and tactic style warnings.
- Project replay passed with `lake env leanchecker --verbose Hilbert193`. `lake env leanchecker --fresh --verbose Hilbert193` replayed the root **and imports** into an empty environment (365 s). These reuse Lean's kernel. [Lean4Lean](https://github.com/digama0/lean4lean/tree/61ff34ddcc852e9cec61a73f3e688b6b2011b78e) also checked 287 declarations including the independent expansion module (per-module replay, not all dependencies; this implementation is derived from Lean's kernel).
- Comparator and both its Lean and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) kernels passed for both endpoints, with [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) and [Landrun](https://github.com/Zouuup/landrun/releases/tag/v0.2.0) inside the container. Landrun reported best-effort ABI v4 restrictions. An earlier development revision failed strict comparison because an explicit type annotation reversed two generic universe parameters. The proof revision uses the reference binder; the challenge was not weakened.
- Both historical projects built, and each original coordinate theorem passed its axiom audit and **separate Nanoda export check**. Each was also checked with the same two later files and independent target expansions as extra, untracked modules, never as edits to the original proof. The August project imports all of Mathlib: after an initial read-only cache metadata failure, the dependency cache was prepared separately. Replay of the three extra modules together exceeded 6 GiB; replaying them individually with one thread passed. Neither historical check is described as a fresh replay of its entire library.

## Reproduce

Start with a full Git checkout containing this record. Run in a disposable environment with Elan or the exact Lean 4.33.0 toolchain; do not update the manifest. The following Bash fragment makes clean copies and keeps the two historical builds separate from the later correspondence test. The August sources import all of Mathlib, so allow space for the full dependency cache.

```bash
set -euo pipefail
repo=$(git rev-parse --show-toplevel)
proof=0bf76a07978516a152680611f32f5b3fd76df61a
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master
export LEAN_NUM_THREADS=2
for rev in "$proof" 218241cac529b6b5b0abc2d01a6eb5a683668439 e9cc5418101fb4276ad60b4b7892f8480770c05e; do
  dir=$(mktemp -d)
  git clone --quiet --no-hardlinks --no-checkout "$repo" "$dir"
  git -C "$dir" checkout --detach "$rev"
  (
    cd "$dir/formal/Hilbert193"
    lake env lean --version
    lake exe cache get
    lake build
    lake env lean Hilbert193/AxiomAudit.lean
    if [[ $rev != "$proof" ]]; then
      # Additional harness only. Neither file existed at these old revisions.
      for f in Affine Erdos193; do
        git -C "$repo" show "$proof:formal/Hilbert193/Hilbert193/$f.lean" > "Hilbert193/$f.lean"
      done
    fi
    cp "$repo/verification/Independent.lean" Hilbert193/
    lake build +Hilbert193.Independent
    lake env lean Hilbert193/Independent.lean
    printf 'import Hilbert193.Independent\n#print axioms Hilbert193.erdos_193\n#print axioms Hilbert193.erdos_193_real\n' > "$dir/Check.lean"
    lake env lean "$dir/Check.lean"
    git diff --exit-code
  )
done
```

In a **separate** disposable checkout of the proof revision, after installing the pinned dependencies as above, test statement identity and the exported solution with [Comparator](https://github.com/leanprover/comparator/tree/3927ad383f208ae977c340a91c48ac9b497d2097). Put `comparator`, `lean4export`, `nanoda_bin` and `landrun` on `PATH`. From `formal/Hilbert193`, with `repo` still pointing at the checkout containing this record:

```bash
cp "$repo/verification/"{Spec,Challenge}.lean Hilbert193/
lake build +Hilbert193.Spec
lake env comparator "$repo/verification/config.json"
```

`Spec.lean` imports only Mathlib and uses the reference vocabulary (see the [upstream license](../formal/Hilbert193/LICENSE-FormalConjectures.txt)). `Challenge.lean` proves the test statements via strict height and the explicit walk, sharing the construction and affine lemma, not the solution module. It is **not** an independent discovery. Challenge and solution deliberately declare the same names in different module graphs; never import them together. There are no definition holes. The comparison checks the target types and reachable definitions, and checks the **solution** proofs. It does not decide correspondence to natural language.
