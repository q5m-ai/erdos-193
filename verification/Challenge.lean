import Hilbert193.Spec
import Hilbert193.Affine

-- Isolated checker input, not compiled into the submission. The specification
-- uses only Spec and Mathlib, not the predicates or results in Erdos193.lean.
-- Instead of a hole, discharge it here via strict height and the explicit walk;
-- this alternative derivation shares the old proof and Affine.lean, but not
-- the candidate transfer theorem. Comparator compares the statements and their
-- reachable definitions, then checks the exported *solution* proof.
namespace Hilbert193
open Set

private theorem checkViaHeight (K : Type) [Field K] [CharZero K] :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple K (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → K)) := by
  let a := fun n => (taggedLift n).coords
  have inj : Function.Injective a := by
    intro i j h
    apply taggedHeight_strictMono.injective
    exact Nat.cast_injective (R := ℤ) (show (taggedHeight i : ℤ) = taggedHeight j from congrFun h 2)
  intro claim
  have triple := claim _ (finiteStepMenu_finite.image Point3.coords) a
    (fun n => ⟨_, taggedLift_step_mem n, displacement_coords _ _⟩) (infinite_range_of_injective inj)
  obtain ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, _, ⟨k,rfl⟩, ij,jk,ik,col⟩ := triple
  have ij' : i ≠ j := by rintro rfl; exact ij rfl
  have jk' : j ≠ k := by rintro rfl; exact jk rfl
  have ik' : i ≠ k := by rintro rfl; exact ik rfl
  let f := fun n => (taggedLift n).over K
  have bad {a b c : ℕ} (hab : a < b) (hbc : b < c) :
      ¬ Collinear K ({f a, f b, f c} : Set (Fin 3 → K)) :=
    fun hh => taggedLift_no_three hab hbc (orderedCollinear_of_collinear K hh)
  change Collinear K ({f i, f j, f k} : Set (Fin 3 → K)) at col
  by_cases h : i < j
  · by_cases h' : j < k
    · exact bad h h' col
    rw [Set.pair_comm (f j)] at col
    by_cases h'' : i < k
    · exact bad h'' (by omega : k < j) col
    rw [Set.insert_comm] at col
    exact bad (by omega : k < i) h col
  · rw [Set.insert_comm] at col
    by_cases h' : i < k
    · exact bad (by omega : j < i) h' col
    rw [Set.pair_comm (f i)] at col
    by_cases h'' : j < k
    · exact bad h'' (by omega : k < i) col
    rw [Set.insert_comm] at col
    exact bad (by omega : k < j) (by omega : j < i) col

theorem erdos_193 :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → ℚ)) :=
  checkViaHeight ℚ

theorem erdos_193_real :
    ¬ ∀ S : Set (Fin 3 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 3 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℝ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 3 → ℝ)) :=
  checkViaHeight ℝ
end Hilbert193
