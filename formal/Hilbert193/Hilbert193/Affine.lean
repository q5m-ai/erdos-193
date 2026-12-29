import Hilbert193.Continuity
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases

/-!
# From the integer chord equations to affine geometry

This file uses only the `Point3`, `displacement` and `OrderedCollinear` interface
shared by the Hilbert and Gaussian proofs. In particular, the forward implication
needs no division by a height difference, even when points coincide.
-/

namespace Hilbert193

/-- Read the three integer fields in x, y, z order. -/
def Point3.coords (p : Point3) : Fin 3 → ℤ := ![p.x, p.y, p.z]

theorem Point3.coords_injective : Function.Injective Point3.coords := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have hx : x = x' := congrFun h 0
  have hy : y = y' := congrFun h 1
  have hz : z = z' := congrFun h 2
  rw [hx, hy, hz]

theorem displacement_coords (p q : Point3) :
    (displacement p q).coords = q.coords - p.coords := by
  funext i
  fin_cases i <;> rfl

variable (K : Type*) [Field K]

/-- The same point with coordinates cast to the scalar field. -/
def Point3.over (p : Point3) : Fin 3 → K := (↑) ∘ p.coords

variable [CharZero K] {p q r : Point3}

/-- With origin `q` the two chords are multiples of one vector, so their
`(z,x)` and `(z,y)` minors vanish. Reflect the equations back to the integers. -/
theorem orderedCollinear_of_collinear
    (h : Collinear K ({p.over K, q.over K, r.over K} : Set (Fin 3 → K))) :
    OrderedCollinear p q r := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := q.over K) (by simp)).mp h
  obtain ⟨a, ha⟩ := hv (p.over K) (by simp)
  obtain ⟨b, hb⟩ := hv (r.over K) (by simp)
  have minor (i : Fin 3) :
      (r.coords 2 - q.coords 2) * (q.coords i - p.coords i) =
        (q.coords 2 - p.coords 2) * (r.coords i - q.coords i) := by
    have eq : (r.over K 2 - q.over K 2) * (q.over K i - p.over K i) =
        (q.over K 2 - p.over K 2) * (r.over K i - q.over K i) := by
      rw [ha, hb]
      simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    unfold Point3.over at eq
    simp only [Function.comp_apply] at eq
    exact_mod_cast eq
  exact ⟨minor 0, minor 1⟩

/-- Conversely, a nonzero first height gap lets us recover the affine parameter.
The hypothesis matters: the two equations alone say nothing in a horizontal plane. -/
theorem orderedCollinear_iff_collinear (hz : q.z ≠ p.z) :
    OrderedCollinear p q r ↔ Collinear K ({p.over K, q.over K, r.over K} : Set (Fin 3 → K)) := by
  refine ⟨fun h => ?_, orderedCollinear_of_collinear K⟩
  have minor (i : Fin 3) :
      (r.z - q.z) * (q.coords i - p.coords i) =
        (q.z - p.z) * (r.coords i - q.coords i) := by
    fin_cases i
    · exact h.1
    · exact h.2
    · exact mul_comm (r.z - q.z) (q.z - p.z)
  apply (collinear_iff_of_mem (p₀ := q.over K) (by simp)).mpr
  refine ⟨q.over K - p.over K, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · refine ⟨((r.z : K) - q.z) / ((q.z : K) - p.z), ?_⟩
    rw [eq_vadd_iff_vsub_eq, vsub_eq_sub]
    funext i
    have hne : (q.z : K) - p.z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hz)
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
    simp only [Pi.sub_apply, Point3.over, Function.comp_apply]
    exact_mod_cast (minor i).symm

end Hilbert193
