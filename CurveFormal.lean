module

public import FormalMap
public import CurvePullback
public import CompletedSource

/-! Liu v3, p. 384. Compare a pullback on the formal neighbourhood of
the fibre with the actual generic projection on the punctured fibre. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFormal
open Quadratic LocalFactors CompletedFibre Fibre.Affine TensorProduct HahnSeries
attribute [local instance] CompletedFibre.fibreAlgebra

section
variable {A B D : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [CommRing B] [CommRing D] [IsDedekindDomain D]
  [Algebra A B] [Algebra A D] [Module.Finite A D] [Module.IsTorsionFree A D]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (c : p.primesOver B)
  (y : p.primesOver D) (f : D →ₐ[A] B) (hf : y.val ≤ c.val.comap f.toRingHom)
  (dc : discAt c ≃+* O) (u : AdicCompletion p A →+* O)

local notation "T" => AdicCompletion p A
local notation "P" => p.primesOver D

theorem pull_base (hu : ∀ a : A,
    (u (algebraMap A T a) : L) = CompletedOrder.affine c.val dc (algebraMap A B a)) (t : T) :
    dc (FormalMap.pull f.toRingHom hf (baseMap p D hp y t)) = u t := by
  have h : p ≤ c.val.comap (algebraMap A B) := (Ideal.over_def c.val p).le
  have h₁ : (FormalMap.pull f.toRingHom hf).comp (baseMap p D hp y) =
      FormalMap.pull (algebraMap A B) h := by
    apply FormalMap.unique
    intro a
    rw [RingHom.comp_apply, Curve.baseMap_apply, FormalMap.pull_affine,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  have h₂ : dc.symm.toRingHom.comp u = FormalMap.pull (algebraMap A B) h := by
    apply FormalMap.unique
    intro a
    apply dc.injective
    change dc (dc.symm (u (algebraMap A T a))) = _
    rw [RingEquiv.apply_symm_apply]
    exact ofPowerSeries_injective (Γ := ℤ) (hu a)
  rw [← RingHom.comp_apply, h₁, ← h₂]
  exact dc.apply_symm_apply _

/-- The values on the two factors determine the map on the entire formal fibre. -/
theorem extend_projection (δ : (∀ z : P, discAt z) →+* L)
    (hD : ∀ x : D, δ (completed p D hp (1 ⊗ₜ[A] x)) = CompletedOrder.affine c.val dc (f x))
    (hT : ∀ t : T, δ (completed p D hp (t ⊗ₜ[A] (1 : D))) = (u t : L))
    (r : ∀ z : P, discAt z) :
    δ r = (dc (FormalMap.pull f.toRingHom hf (r y)) : L) := by
  have hu (a : A) : (u (algebraMap A T a) : L) =
      CompletedOrder.affine c.val dc (algebraMap A B a) := by
    rw [← hT, Algebra.TensorProduct.tmul_one_eq_one_tmul, hD, AlgHom.commutes]
  obtain ⟨z, rfl⟩ := (completed p D hp).surjective r
  induction z using TensorProduct.inductionOn with
  | add v w ih jh =>
    rw [map_add, map_add, ih, jh, Pi.add_apply, map_add, map_add, map_add]
  | tmul t x =>
    have he : t ⊗ₜ[A] x = (t ⊗ₜ[A] (1 : D)) * ((1 : T) ⊗ₜ[A] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [he, map_mul, map_mul, hT, hD, Pi.mul_apply, completed_one_tmul,
      map_mul, FormalMap.pull_affine, map_mul, map_mul]
    exact congrArg (fun v : O => (v : L) * CompletedOrder.affine c.val dc (f x))
      (pull_base p hp c y f hf dc u hu t).symm

variable [Fact (p ≠ 0)] [IsDomain (AdicCompletion p A)]
  (M : Type) [Field M] [Algebra A M] [Algebra M L] [Algebra (AdicCompletion p A) M]
  [IsFractionRing (AdicCompletion p A) M] [IsScalarTower A (AdicCompletion p A) M]
  (F : p.primesOver D → Type) [∀ z, Field (F z)] [∀ z, Algebra (discAt z) (F z)]
  [∀ z, Algebra (AdicCompletion p A) (F z)] [∀ z, Algebra M (F z)]
  [∀ z, IsScalarTower (AdicCompletion p A) M (F z)]
  [∀ z, IsScalarTower (AdicCompletion p A) (discAt z) (F z)]
  [∀ z, IsIntegralClosure (discAt z) (AdicCompletion p A) (F z)]
  [∀ z, Algebra.IsAlgebraic M (F z)]

/-- A homomorphism on the generic fibre which agrees on affine functions with
a projection agrees on arbitrary tuples of formal functions as well. -/
theorem projected
    (hu : ∀ t : T, algebraMap M L (algebraMap T M t) = (u t : L))
    (π : (∀ z, F z) →ₐ[M] L)
    (hπ : ∀ x : D, π (punctured p D M F (1 ⊗ₜ[A] x)) = CompletedOrder.affine c.val dc (f x))
    (r : ∀ z : P, discAt z) :
    π (fun z => algebraMap (discAt z) (F z) (r z)) =
      (dc (FormalMap.pull f.toRingHom hf (r y)) : L) := by
  let ρ : (∀ z : P, discAt z) →+* ∀ z, F z :=
    RingHom.pi fun z => (algebraMap (discAt z) (F z)).comp (Pi.evalRingHom discAt z)
  let h := (Fact.out : p ≠ 0)
  refine extend_projection p h c y f hf dc u (π.toRingHom.comp ρ) ?_ ?_ r
  · intro x
    refine (congrArg π ?_).trans (hπ x)
    funext z
    change algebraMap (discAt z) (F z) (completed p D h (1 ⊗ₜ[A] x) z) = _
    rw [completed_one_tmul, punctured_one]
  · intro t
    refine (congrArg π ?_).trans ((π.commutes (algebraMap T M t)).trans (hu t))
    funext z
    change algebraMap (discAt z) (F z) (algebraMap T (discAt z) t) =
      algebraMap M (F z) (algebraMap T M t)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end

variable (G : Type) [Group G] {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
  [CommRing B] [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
  {n : ℕ} [MulAction G (Fin n)] (p : Ideal A) [p.IsMaximal] [Fact (p ≠ 0)]
  (c : p.primesOver B)
  [IsDedekindDomain (invariant G A B (Fin n))] [Module.Finite A (invariant G A B (Fin n))]
  [Module.IsTorsionFree A (invariant G A B (Fin n))]
  [IsDomain (AdicCompletion p A)] [Algebra A L]
  (F : p.primesOver (invariant G A B (Fin n)) → Type) [∀ y, Field (F y)]
  [∀ y, Algebra (discAt y) (F y)] [∀ y, Algebra (AdicCompletion p A) (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) (discAt y) (F y)]
  [∀ y, IsIntegralClosure (discAt y) (AdicCompletion p A) (F y)]
  (d : AdicCompletion p A ≃+* O) (dc : discAt c ≃+* O)
  (hc : ∀ a : A, CompletedOrder.affine c.val dc (algebraMap A B a) = algebraMap A L a)

local notation "D" => (invariant G A B (Fin n))
local notation "κ" => (upstairsMap p c dc hc)
local notation "Y" => p.primesOver D

section
variable [Algebra A K] [IsScalarTower A K L] [Algebra (AdicCompletion p A) K]
  [IsFractionRing (AdicCompletion p A) K] [IsScalarTower A (AdicCompletion p A) K]
  [∀ y, Algebra K (F y)] [∀ y, IsScalarTower (AdicCompletion p A) K (F y)]
  [∀ y, Algebra.IsAlgebraic K (F y)]

theorem ramified (hd : baseDisc.comp d.toRingHom = algebraMap (AdicCompletion p A) K)
    (j : Fin n) (r : ∀ y : Y, discAt y) :
    puncture G p (punctured p D K F) κ j (fun y => algebraMap (discAt y) (F y) (r y)) =
      (dc (FormalMap.pull (projection G j).toRingHom
        (p := (image G p (c, j)).val) (q := c.val) le_rfl (r (image G p (c, j)))) : L) := by
  refine projected p c (image G p (c, j)) (projection G j) le_rfl dc
    (discBaseChange.comp d.toRingHom) K F ?_ _ ?_ r
  · intro t
    rw [← hd]
    exact (coe_discBaseChange (d t)).symm
  · intro x
    rw [puncture_pure]
    change 1 * κ (projection G j x) = _
    rw [one_mul]
    rfl
end

section
variable [Algebra (AdicCompletion p A) L] [IsFractionRing (AdicCompletion p A) L]
  [IsScalarTower A (AdicCompletion p A) L] [∀ y, Algebra L (F y)]
  [∀ y, IsScalarTower (AdicCompletion p A) L (F y)] [∀ y, Algebra.IsAlgebraic L (F y)]

theorem unramified (hd : (ofPowerSeries ℤ ℂ).comp d.toRingHom = algebraMap (AdicCompletion p A) L)
    (j : Fin n) (r : ∀ y : Y, discAt y) :
    UnramifiedSource.puncture G p (punctured p D L F) κ j
      (fun y => algebraMap (discAt y) (F y) (r y)) =
      (dc (FormalMap.pull (projection G j).toRingHom
        (p := (image G p (c, j)).val) (q := c.val) le_rfl (r (image G p (c, j)))) : L) := by
  refine projected p c (image G p (c, j)) (projection G j) le_rfl dc d.toRingHom L F ?_ _ ?_ r
  · intro t
    rw [← hd]
    rfl
  · intro x
    rw [UnramifiedSource.puncture_pure, one_mul]
    rfl
end

end Liu1912.CurveFormal
