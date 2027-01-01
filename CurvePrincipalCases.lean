module

public import CurvePrincipalDiamond
public import CurveDirectSource

/-! The three source theorems, with the input sections indexed by
the nonzero subspaces ker(ad e) in positive degrees. The only Lie
restriction isomorphism needed here is Chevalley restriction. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme PairGlue TensorProduct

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
    (h : D.Hitchin π d σ deck)
    [Fintype R] [Module.Finite ℂ M] [P.IsReduced] [Finite Δ]
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hd : D.Diamond C h)
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg

set_option maxHeartbeats 3200000 in
theorem Actions.source_D4 (c : Xmin.Numbered B ι D4.table) (size : 3 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    ∀ F : DifferentialAtlas π, DirectSource B ι (D.inFrame C h F) (D.simple C h hd F)
      c Table.checked_D4 hdim tor := by
  refine ⟨Xmin.span_D4 c, Xmin.integral_D4 pin c size, fun F => ?_⟩
  exact GeometricSource.direct B ι hdim tor _ (D.simple C h hd F) c Table.checked_D4
    (characteristic_D4 pin hdim tor _ (D.simple C h hd F) hg c size).2.2

set_option maxHeartbeats 3200000 in
theorem Actions.source_triality (c : Xmin.Numbered B ι D4.table) (size : 6 ∣ Nat.card Δ) :
    letI := Xmin.labelAction η c Table.checked_D4
    (∃ a : Δ, ∀ t, (SemidirectProduct.inr a : GroupOf η) • t = D4.swap t) ∧
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    ∀ F : DifferentialAtlas π, DirectSource B ι (D.inFrame C h F) (D.simple C h hd F)
      c Table.checked_D4 hdim tor := by
  obtain ⟨a, ha⟩ := pin.swap_D4 c size
  refine ⟨⟨a, Xmin.swap η c a ha⟩, ?_⟩
  exact D.source_D4 C h hdim tor hd hg c (dvd_trans (by decide : 3 ∣ 6) size)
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
    (h : D.Hitchin π d σ deck)
    [Fintype R] [Module.Finite ℂ M] [P.IsReduced] [Finite Δ]
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hd : D.Diamond C h)
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg

set_option maxHeartbeats 3200000 in
theorem Actions.source_E6 (c : Xmin.Numbered B ι E6.table) (size : 2 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    ∀ F : DifferentialAtlas π, DirectSource B ι (D.inFrame C h F) (D.simple C h hd F)
      c Table.checked_E6 hdim tor := by
  refine ⟨Xmin.span_E6 c, Xmin.integral_E6 pin c size, fun F => ?_⟩
  exact GeometricSource.direct B ι hdim tor _ (D.simple C h hd F) c Table.checked_E6
    (characteristic_E6 pin hdim tor _ (D.simple C h hd F) hg c size).2.2
end

end Liu1912.Cartan.Based.Principal
