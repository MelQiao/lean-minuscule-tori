module

public import CurveHitAssociatedBasis
public import CurveHitGraded
public import CurveHitchin

/-! From the finite sum of original twisted sections to the existing
characteristic. The inverse on forms does not use the Kostant isomorphism.
Only recovering a tuple from the characteristic uses it. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas
open scoped DirectSum

namespace Hit

variable {X Z : Scheme.{0}} {Δ : Type} [Group Δ]
    {I : Type} [Fintype I] (S : I → Type)
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] [∀ i, Module.Finite ℂ (S i)]
    (grade : I → ℕ) (δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i))
    (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d)

def twistGradedEquiv :
    (Π₀ i, TwistSection (δ i) π d σ deck (grade i + 1)) ≃
      (Π₀ i, BasisSection (δ i) π d σ deck (grade i + 1)) :=
  (DFinsupp.equivFunOnFintype.trans
    (Equiv.piCongrRight fun i => twistBasisEquiv (δ i) π d σ deck (grade i + 1))).trans
      DFinsupp.equivFunOnFintype.symm

theorem twistGraded_apply (h : Π₀ i, TwistSection (δ i) π d σ deck (grade i + 1)) (i : I) :
    twistGradedEquiv S grade δ π d σ deck h i = (h i).tensor := by
  change DFinsupp.equivFunOnFintype
    (DFinsupp.equivFunOnFintype.symm (fun j => (h j).tensor)) i = _
  rw [Equiv.apply_symm_apply]

variable [CompactSpace X] [X.IsSeparated] (F : DifferentialAtlas π)

def twistTensorEquiv :
    (Π₀ i, TwistSection (δ i) π d σ deck (grade i + 1)) ≃
      (∀ i, TensorSection (δ i) π d σ deck F (grade i + 1)) :=
  ((twistGradedEquiv S grade δ π d σ deck).trans (gradedEquiv S grade δ π d σ deck F)).trans
    (Equiv.piCongrRight fun i => (componentEquiv (δ i) π d σ deck F (grade i + 1)).symm)

theorem twistTensor_apply (h : Π₀ i, TwistSection (δ i) π d σ deck (grade i + 1)) (i : I) :
    twistTensorEquiv S grade δ π d σ deck F h i = (h i).tensor.atlas F := by
  change (componentEquiv (δ i) π d σ deck F (grade i + 1)).symm
    ((componentEquiv (δ i) π d σ deck F (grade i + 1))
      ((twistGradedEquiv S grade δ π d σ deck h i).atlas F)) = _
  rw [Equiv.symm_apply_apply, twistGraded_apply]

end Hit

namespace Kostant
open PairGlue

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
    {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A}
    {J : Type} [Fintype J] {S : J → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {grade : J → ℕ} {δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)}
    (K : Slice η G t grade δ)
    [∀ i, Module.Finite ℂ (S i)]
    (h : Π₀ i, Hit.TwistSection (δ i) π d σ deck (grade i + 1))

def Slice.twistedCharacteristic (F : DifferentialAtlas π) : Section η π d σ deck F :=
  K.characteristicOf (fun i => (h i).tensor.atlas F)

variable [CompactSpace X] [X.IsSeparated] [Finite P.weylGroup]

def Slice.twistedHitEquiv (hk : K.IsKostant) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π) :
    (Π₀ i, Hit.TwistSection (δ i) π d σ deck (grade i + 1)) ≃ Section η π d σ deck F :=
  (Hit.twistTensorEquiv S grade δ π d σ deck F).trans (K.hitEquiv hk π d σ deck F)

theorem Slice.twistedHitEquiv_apply (hk : K.IsKostant) :
    K.twistedHitEquiv hk π d σ deck F h = K.twistedCharacteristic h F := by
  rw [Slice.twistedHitEquiv, Equiv.trans_apply, Slice.hitEquiv_apply,
    Slice.twistedCharacteristic]
  exact congrArg K.characteristicOf (funext (Hit.twistTensor_apply S grade δ π d σ deck F h))

end Kostant
end Liu1912.Cartan.Based
