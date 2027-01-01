module

public import CurveAllModels
public import CurvePrincipalAssociated
public import CurvePrincipalCases

/-! Set-up 19.1(b)(ii) to Construction 19.3(1–2) and the local
source in Proposition 19.13. One may start with the associated
sections and use any smooth proper model of the regular pair space. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme PairGlue TensorProduct

set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {r : ℕ} {ι : Fin r ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin r) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    (h : D.AssociatedHitchin π d σ deck)
    [Fintype R] [Module.Finite ℂ M] [P.IsReduced] [Finite Δ]
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

def Actions.Models {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m}
    (c : Xmin.Numbered B ι T) (hc : T.Checked) (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hd : D.Diamond C (D.associatedHitchinEquiv π d σ deck h)) : Prop :=
  Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
  let h' := D.associatedHitchinEquiv π d σ deck h
  ∀ F : DifferentialAtlas π,
    D.inFrame C h' F = (D.slice C).twistedCharacteristic h F ∧
    DirectSource B ι (D.inFrame C h' F) (D.simple C h' hd F) c hc hdim tor ∧
    OnEveryModel B ι (D.inFrame C h' F) (D.simple C h' hd F) c hc hdim tor

end

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {ι : Fin 4 ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin 4) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    (h : D.AssociatedHitchin π d σ deck)
    [Fintype R] [Module.Finite ℂ M] [P.IsReduced] [Finite Δ]
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hd : D.Diamond C (D.associatedHitchinEquiv π d σ deck h))
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg

theorem Actions.associated_D4 (c : Xmin.Numbered B ι D4.table)
    (size : 3 ∣ Nat.card Δ) :
    D.Models C h c Table.checked_D4 hdim tor hd := by
  refine ⟨Xmin.span_D4 c, Xmin.integral_D4 pin c size, fun F => ?_⟩
  let h' := D.associatedHitchinEquiv π d σ deck h
  have geom := (characteristic_D4 pin hdim tor _ (D.simple C h' hd F) hg c size).2.2
  exact ⟨D.associated_inFrame C h F,
    GeometricSource.direct B ι hdim tor _ _ c Table.checked_D4 geom,
    GeometricSource.on_every_model B ι hdim tor _ _ hg c Table.checked_D4 D4.localData
      (pin.diagram_D4 c size) graph_D4 geom⟩

theorem Actions.associated_triality (c : Xmin.Numbered B ι D4.table)
    (size : 6 ∣ Nat.card Δ) :
    letI := Xmin.labelAction η c Table.checked_D4
    (∃ a : Δ, ∀ t, (SemidirectProduct.inr a : GroupOf η) • t = D4.swap t) ∧
    D.Models C h c Table.checked_D4 hdim tor hd := by
  obtain ⟨a, ha⟩ := pin.swap_D4 c size
  exact ⟨⟨a, Xmin.swap η c a ha⟩,
    D.associated_D4 C h hdim tor hd hg c (dvd_trans (by decide : 3 ∣ 6) size)⟩

end

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {ι : Fin 6 ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin 6) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    (h : D.AssociatedHitchin π d σ deck)
    [Fintype R] [Module.Finite ℂ M] [P.IsReduced] [Finite Δ]
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hd : D.Diamond C (D.associatedHitchinEquiv π d σ deck h))
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg

theorem Actions.associated_E6 (c : Xmin.Numbered B ι E6.table)
    (size : 2 ∣ Nat.card Δ) :
    D.Models C h c Table.checked_E6 hdim tor hd := by
  refine ⟨Xmin.span_E6 c, Xmin.integral_E6 pin c size, fun F => ?_⟩
  let h' := D.associatedHitchinEquiv π d σ deck h
  have geom := (characteristic_E6 pin hdim tor _ (D.simple C h' hd F) hg c size).2.2
  exact ⟨D.associated_inFrame C h F,
    GeometricSource.direct B ι hdim tor _ _ c Table.checked_E6 geom,
    GeometricSource.on_every_model B ι hdim tor _ _ hg c Table.checked_E6 E6.localData
      (pin.diagram_E6 c size) graph_E6 geom⟩

end

end Liu1912.Cartan.Based.Principal

