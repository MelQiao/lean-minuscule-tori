module

public import CurveCanonicalForms
public import Mathlib.RingTheory.Etale.Kaehler

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential

theorem differential_base_change {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (z : A)
    (h : ∃ b : A ≃ₗ[A] Ω[A⁄R], b 1 = D R A z) :
    ∃ b : B ≃ₗ[B] Ω[B⁄R], b 1 = D R B (algebraMap A B z) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨((AlgebraTensorModule.rid A B B).symm.trans (b.baseChange A B A _)).trans
    (tensorKaehlerEquivOfFormallyEtale R A B), ?_⟩
  rw [LinearEquiv.trans_apply, ← LinearEquiv.eq_symm_apply, LinearEquiv.trans_apply,
    AlgebraTensorModule.rid_symm_apply, LinearEquiv.baseChange_tmul, hb,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) {U S : X.Opens}

theorem restriction_etale (hU : IsAffineOpen U) (hS : IsAffineOpen S) (e : S ≤ U) :
    (X.presheaf.map (homOfLE e).op).hom.Etale := by
  have h := Etale.etale_appLE (𝟙 X) hU hS e
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE e).op).hom.Etale at h
  rw [Category.id_comp] at h
  exact h

theorem restriction_tower (e : S ≤ U) :
    letI := (constants π U).toAlgebra
    letI := (constants π S).toAlgebra
    letI := (X.presheaf.map (homOfLE e).op).hom.toAlgebra
    IsScalarTower ℂ Γ(X, U) Γ(X, S) := by
  let _ := (constants π U).toAlgebra
  let _ := (constants π S).toAlgebra
  let _ := (X.presheaf.map (homOfLE e).op).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change constants π S = (X.presheaf.map (homOfLE e).op).hom.comp (constants π U)
  unfold constants
  rw [← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.appLE_map]

def DifferentialFrame.of_basis (hU : IsAffineOpen U) (z : Γ(X, U))
    (h : letI := (constants π U).toAlgebra
         ∃ b : Γ(X, U) ≃ₗ[Γ(X, U)] Ω[Γ(X, U)⁄ℂ], b 1 = D ℂ Γ(X, U) z) :
    DifferentialFrame π U where
  z := z
  basis S e hS := by
    let _ := (constants π U).toAlgebra
    let _ := (constants π S).toAlgebra
    let _ := (X.presheaf.map (homOfLE e).op).hom.toAlgebra
    have := restriction_tower π e
    have : Algebra.Etale Γ(X, U) Γ(X, S) := restriction_etale hU hS e
    exact differential_base_change (B := Γ(X, S)) z h

end Liu1912.Cartan.Based
