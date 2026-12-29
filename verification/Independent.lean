import Hilbert193.Erdos193

-- Direct mathematical specification. No use of project predicates in the types.
namespace Independent

open Set

theorem rational :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite → ∀ a : ℕ → Fin 3 → ℤ,
      (∀ n : ℕ, a (n+1) - a n ∈ S) → (range a).Infinite →
        ∃ x ∈ range (fun n i => (a n i : ℚ)),
        ∃ y ∈ range (fun n i => (a n i : ℚ)),
        ∃ z ∈ range (fun n i => (a n i : ℚ)),
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear ℚ ({x, y, z} : Set (Fin 3 → ℚ)) :=
  Hilbert193.erdos_193

theorem real :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite → ∀ a : ℕ → Fin 3 → ℤ,
      (∀ n : ℕ, a (n+1) - a n ∈ S) → (range a).Infinite →
        ∃ x ∈ range (fun n i => (a n i : ℝ)),
        ∃ y ∈ range (fun n i => (a n i : ℝ)),
        ∃ z ∈ range (fun n i => (a n i : ℝ)),
        x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear ℝ ({x, y, z} : Set (Fin 3 → ℝ)) :=
  Hilbert193.erdos_193_real

end Independent
