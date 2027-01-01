module

public import CurveAdjoint
public import Mathlib.Algebra.Polynomial.RingDivision

/-! An identity in B[T] can be verified at nonzero complex
scalars for any complex algebra B, even one with nilpotents.
A difference of two distinct scalars maps to a unit. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra
open Polynomial

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem zero_of_scalars (p : B[X]) (h : {z : ℂ | p.eval (algebraMap ℂ B z) = 0}.Infinite) :
    p = 0 := by
  nontriviality B
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    obtain ⟨z, hz⟩ := h.nonempty
    obtain ⟨q, eq⟩ := (dvd_iff_isRoot.mpr (show p.IsRoot (algebraMap ℂ B z) from hz))
    by_cases hq : q = 0
    · rw [eq, hq, mul_zero]
    have lt : q.natDegree < n := by
      rw [eq, (monic_X_sub_C _).natDegree_mul' hq, natDegree_X_sub_C] at hn
      omega
    refine (hq (ih q.natDegree lt q ?_ rfl)).elim
    apply Set.Infinite.mono _ (h.sdiff (Set.finite_singleton z))
    rintro w ⟨hw, ne⟩
    change w ≠ z at ne
    change p.eval (algebraMap ℂ B w) = 0 at hw
    rw [eq, eval_mul, eval_sub, eval_X, eval_C, ← map_sub] at hw
    exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map
      (algebraMap ℂ B)).mul_right_eq_zero.mp hw

theorem interpolate (p q : B[X])
    (h : ∀ z : ℂˣ, p.eval (algebraMap ℂ B z.val) = q.eval (algebraMap ℂ B z.val)) :
    p = q := by
  apply sub_eq_zero.mp
  apply zero_of_scalars
  refine Set.Infinite.mono ?_ ((Set.infinite_univ : Set.Infinite (Set.univ : Set ℂ)).sdiff
    (Set.finite_singleton 0))
  rintro z ⟨_, hz⟩
  change (p - q).eval _ = 0
  rw [eval_sub, sub_eq_zero]
  exact h (Units.mk0 z hz)

def evaluate (u : B) : B[X] →ₐ[ℂ] B :=
  ⟨evalRingHom u, by intro z; exact eval_C.trans rfl⟩

end Liu1912.Cartan.Based.Kostant
