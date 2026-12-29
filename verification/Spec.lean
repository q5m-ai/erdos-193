import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Real.Basic

-- Trusted statement vocabulary only. The mathematical definitions are from
-- FormalConjectures/ErdosProblems/193.lean at d3b74b2516d5aff14ed558968a7459b6718af234
-- (Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
namespace Hilbert193

def IsSWalk {V : Type*} [AddCommGroup V] (S : Set V) (a : ℕ → V) : Prop :=
  ∀ n, a (n + 1) - a n ∈ S

def HasCollinearTriple (R) {V : Type*} [DivisionRing R] [AddCommGroup V] [Module R V] (A : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Collinear R ({x, y, z} : Set V)

end Hilbert193
