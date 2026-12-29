import Hilbert193.Affine
import Mathlib.Data.Real.Basic

/-!
# Erdős 193 in the language of affine geometry

Statement attribution: the predicates and rational statement are adapted from
Google DeepMind's `FormalConjectures/ErdosProblems/193.lean` at revision
d3b74b2516d5aff14ed558968a7459b6718af234, Copyright 2026 The Formal Conjectures
Authors, Apache-2.0 (see `LICENSE-FormalConjectures.txt`). We use a separate
namespace and supply proofs here, without importing conjectures or their metadata.

The only construction-specific input to either final proof is the historical
`erdos193_unconditional`. In fact, even injectivity follows from its conclusion.
-/

namespace Hilbert193

open Set

/-- Every successive displacement is in the same set. -/
def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

/-- Three pairwise distinct members of the set on one affine line. -/
def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V]
    [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

variable {P : ℕ → Point3}

/-- If two vertices agree, appending the successor of the later index gives
an ordered triple satisfying both equations, with zero first chord. -/
theorem coords_injective_of_no_three
    (h : ∀ ⦃i j k⦄, i < j → j < k → ¬ OrderedCollinear (P i) (P j) (P k)) :
    Function.Injective (Point3.coords ∘ P) := by
  have ne {i j : ℕ} (hij : i < j) : P i ≠ P j := by
    intro e
    apply h hij (Nat.lt_succ_self j)
    rw [e]
    simp [OrderedCollinear]
  intro i j e
  have he : P i = P j := Point3.coords_injective e
  exact le_antisymm (le_of_not_gt fun hj => ne hj he.symm) (le_of_not_gt fun hi => ne hi he)

variable (K : Type*) [Field K] [CharZero K]

/-- Sort the indices, not the points. Collinearity is a property of a set,
so it is unaffected by any of the six possible orders. -/
theorem not_collinear_of_no_three
    (h : ∀ ⦃i j k⦄, i < j → j < k → ¬ OrderedCollinear (P i) (P j) (P k))
    {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear K ({(P i).over K, (P j).over K, (P k).over K} : Set (Fin 3 → K)) := by
  intro hc
  have bad {a b c : ℕ} (hab : a < b) (hbc : b < c)
      (hs : ({(P a).over K, (P b).over K, (P c).over K} : Set (Fin 3 → K)) ⊆
        {(P i).over K, (P j).over K, (P k).over K}) : False :=
    h hab hbc (orderedCollinear_of_collinear K (hc.subset hs))
  rcases lt_or_gt_of_ne hij with ij | ji
  · rcases lt_or_gt_of_ne hjk with jk | kj
    · exact bad ij jk Subset.rfl
    rcases lt_or_gt_of_ne hik with ik | ki
    · exact bad ik kj (by simp [insert_subset_iff])
    · exact bad ki ij (by simp [insert_subset_iff])
  · rcases lt_or_gt_of_ne hik with ik | ki
    · exact bad ji ik (by simp [insert_subset_iff])
    rcases lt_or_gt_of_ne hjk with jk | kj
    · exact bad jk ki (by simp [insert_subset_iff])
    · exact bad kj ji (by simp [insert_subset_iff])

/-- Statement correspondence alone: convert *any* witnesses to the historical
conclusion. No facts about heights, tags or the underlying planar walk are needed. -/
theorem erdos193_of_ordered
    (h : ∃ (S : Set Point3) (P : ℕ → Point3), S.Finite ∧
      (∀ n, displacement (P n) (P (n + 1)) ∈ S) ∧
      (∀ ⦃i j k⦄, i < j → j < k → ¬ OrderedCollinear (P i) (P j) (P k))) :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple K (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → K)) := by
  obtain ⟨S, P, hS, step, avoid⟩ := h
  have walk : IsSWalk (Point3.coords '' S) (Point3.coords ∘ P) :=
    fun n => ⟨_, step n, displacement_coords _ _⟩
  have inf := infinite_range_of_injective (coords_injective_of_no_three avoid)
  intro must
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, _, ⟨k, rfl⟩, hij, hjk, hik, hc⟩ :=
    must _ (hS.image Point3.coords) _ walk inf
  exact not_collinear_of_no_three K avoid (i := i) (j := j) (k := k)
    (by rintro rfl; exact hij rfl) (by rintro rfl; exact hjk rfl) (by rintro rfl; exact hik rfl) hc

/-- Negative answer to Erdős 193, with the Formal Conjectures quantifiers. -/
theorem erdos_193 :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → ℚ)) :=
  erdos193_of_ordered ℚ erdos193_unconditional

/-- The same integer walk problem with collinearity in real affine space. -/
theorem erdos_193_real :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℝ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → ℝ)) :=
  erdos193_of_ordered ℝ erdos193_unconditional

end Hilbert193
