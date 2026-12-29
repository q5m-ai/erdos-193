# Lean formalization

This package formalizes the Gaussian-lattice construction in the joint Stijn Cambie–Erik Kalviainen version of the Erdős Problem 193 paper against pinned Lean 4 and Mathlib revisions.

**Start at [`Hilbert193.erdos_193`](Hilbert193/Erdos193.lean)** (rational affine collinearity) or `Hilbert193.erdos_193_real` (real affine collinearity). Both refute the universal assertion in [Erdős Problem 193](https://www.erdosproblems.com/193). The rational target follows [Formal Conjectures, lines 39–73](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/193.lean#L39-L73), using local transparent predicates and Mathlib's `Collinear`, not an imported problem statement or proof.

The order is `¬ ∀ S, S.Finite → ∀ a, IsSWalk S a → (Set.range a).Infinite → HasCollinearTriple …`. The step set and walk use `Fin 3 → ℤ`. The triple consists of three pairwise distinct points **in the coordinatewise cast range**. Only the collinearity field changes in the real version; the lattice and the infinite-range premise do not. Neither the two-dimensional theorem nor a minimum step count is part of this question.

## Build and audit

From a clean checkout at the revision being checked, with Elan installed:

```bash
cd formal/Hilbert193
lake env lean --version
# Optional binary cache for the pinned dependency closure, not the project.
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master \
  lake exe cache get Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional \
  Mathlib.Data.Real.Basic Mathlib.Tactic.FinCases Mathlib.Data.Nat.BinaryRec \
  Mathlib.NumberTheory.Padics.PadicVal.Basic Mathlib.Algebra.Ring.Parity
lake build
lake env lean Hilbert193/AxiomAudit.lean
lake env leanchecker --verbose Hilbert193
# More expensive: also replay the imported constants into a fresh environment.
lake env leanchecker --fresh Hilbert193
```

Use Lean `v4.33.0` and the checked-in `lake-manifest.json` (Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`); do not run `lake update`. The URL overrides the retired cache endpoint in that version, not the dependency versions. `leanchecker` reuses Lean's kernel, not a separately implemented type checker.

The load-bearing dependency chain is:

1. `GaussianValuation.lean` — the two-adic valuation of a Gaussian chord's squared norm.
2. `Gaussian.lean` — binary recursion for `u_n=i^{s₂(n)}` and `z_n=Σ_{r<n}u_r`, continuity, and the equal-state halving law.
3. `Construction.lean` — Gray-code planar tags, height tags, the all-pairs law, and the no-collinearity theorem.
4. [`Continuity.lean`](Hilbert193/Continuity.lean) — the fixed direction-pair menu, bounds and historical `Hilbert193.erdos193_unconditional`.
5. [`Affine.lean`](Hilbert193/Affine.lean) — integer coordinates, displacement as subtraction, and the affine bridge. With origin `q`, collinearity writes `p − q` and `r − q` as multiples of one vector, so both height minors vanish, even for coincident points. Conversely if `q.z ≠ p.z`, the ratio of the two height gaps gives the affine parameter. Without such a condition three points in a horizontal plane can satisfy both equations without being collinear.
6. [`Erdos193.lean`](Hilbert193/Erdos193.lean) — `erdos193_of_ordered` takes **exactly the old theorem's conclusion**. A repeated vertex would satisfy both equations with the next vertex, so the integer range is infinite. Sorting the indices preserves the three-point set. A triple of distinct range points would give distinct indices and contradict the old obstruction. The two final proofs apply this conversion directly; neither needs any new construction lemma.
7. [`Walk.lean`](Hilbert193/Walk.lean) — explicit `walk`, `steps`, strict-height injectivity, infinite range and `walk_not_collinear` for arbitrary distinct indices over any characteristic-zero field, including `ℚ` and `ℝ`.
8. [`AxiomAudit.lean`](Hilbert193/AxiomAudit.lean) — independently expands both targets and prints the transitive dependencies. Run it separately after the default build.

The affine correspondence is a later, AI-assisted extension. It does not change the Hilbert or Gaussian arguments or attribute the new statements to an earlier revision. The package keeps its historical namespace; the current proof does not import the Hilbert decoder.

The audit reports only Mathlib's standard `propext`, `Classical.choice`, and `Quot.sound`. There are no project-specific axioms, `sorry`s, or finite-computation assumptions in the theorem.
