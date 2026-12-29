import Hilbert193

-- Check the fully expanded problem independently of our predicate names.
-- In particular, the range premise is on integer points, not on indices.
example : ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite → ∀ a : ℕ → Fin 3 → ℤ,
    (∀ n, a (n + 1) - a n ∈ S) → (Set.range a).Infinite →
    let A := Set.range (fun n i ↦ (a n i : ℚ))
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear ℚ ({x, y, z} : Set _) :=
  Hilbert193.erdos_193

example : ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite → ∀ a : ℕ → Fin 3 → ℤ,
    (∀ n, a (n + 1) - a n ∈ S) → (Set.range a).Infinite →
    let A := Set.range (fun n i ↦ (a n i : ℝ))
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear ℝ ({x, y, z} : Set _) :=
  Hilbert193.erdos_193_real

#print axioms Hilbert193.erdos_193
#print axioms Hilbert193.erdos_193_real
#print axioms Hilbert193.erdos193_of_ordered
#print axioms Hilbert193.not_collinear_of_no_three
#print axioms Hilbert193.coords_injective_of_no_three
#print axioms Hilbert193.Point3.coords_injective
#print axioms Hilbert193.displacement_coords
#print axioms Hilbert193.orderedCollinear_of_collinear
#print axioms Hilbert193.orderedCollinear_iff_collinear
#print axioms Hilbert193.steps_finite
#print axioms Hilbert193.walk_step_mem
#print axioms Hilbert193.taggedLift_injective
#print axioms Hilbert193.walk_injective
#print axioms Hilbert193.walk_infinite
#print axioms Hilbert193.taggedLift_collinear_iff
#print axioms Hilbert193.walk_not_collinear

#print axioms Hilbert193.erdos193_unconditional
#print axioms Hilbert193.taggedLift_no_three
#print axioms Hilbert193.tagged_pair_law
#print axioms Hilbert193.gaussian_same_state_pair_law
