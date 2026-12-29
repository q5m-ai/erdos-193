import Hilbert193.Erdos193

/-! # The explicit Gaussian witnesses in standard coordinates -/

namespace Hilbert193

/-- The walk of the paper, without changing its indexing or its coordinates. -/
def walk : ℕ → Fin 3 → ℤ := Point3.coords ∘ taggedLift

/-- The image of the fixed sixteen-state-pair menu, not a set varying with `n`. -/
def steps : Set (Fin 3 → ℤ) := Point3.coords '' finiteStepMenu

theorem steps_finite : steps.Finite := finiteStepMenu_finite.image Point3.coords

theorem walk_step_mem (n : ℕ) : walk (n + 1) - walk n ∈ steps :=
  ⟨_, taggedLift_step_mem n, displacement_coords _ _⟩

theorem taggedLift_injective : Function.Injective taggedLift := by
  intro i j h
  apply taggedHeight_strictMono.injective
  exact Nat.cast_injective (R := ℤ) (congrArg Point3.z h)

theorem walk_injective : Function.Injective walk :=
  Point3.coords_injective.comp taggedLift_injective

theorem walk_infinite : (Set.range walk).Infinite :=
  Set.infinite_range_of_injective walk_injective

variable (K : Type*) [Field K] [CharZero K]

/-- Distinct indices give a nonzero height gap, so on the walk the two tests agree. -/
theorem taggedLift_collinear_iff {i j k : ℕ} (hij : i ≠ j) :
    Collinear K ({(taggedLift i).over K, (taggedLift j).over K, (taggedLift k).over K} :
      Set (Fin 3 → K)) ↔ OrderedCollinear (taggedLift i) (taggedLift j) (taggedLift k) := by
  apply (orderedCollinear_iff_collinear K _).symm
  exact (Nat.cast_injective (R := ℤ)).ne (taggedHeight_strictMono.injective.ne hij.symm)

/-- In particular take `K = ℚ` or `K = ℝ`. There is no order restriction. -/
theorem walk_not_collinear {i j k : ℕ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear K ({(↑) ∘ walk i, (↑) ∘ walk j, (↑) ∘ walk k} : Set (Fin 3 → K)) :=
  not_collinear_of_no_three K (P := taggedLift) (fun _ _ _ => taggedLift_no_three) hij hjk hik

end Hilbert193
