module

public import CurveHitchin
public import CurveHitCases

/-! Set-up 19.1 to the source in Step 2. The inputs h are twisted
tensor differentials. Chevalley restriction is included in K.
Bijectivity of restriction to the slice is not needed in this direction. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A}
    {J : Type} [Fintype J] {S : J → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {grade : J → ℕ} {δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)}
    (K : Slice η G t grade δ)
    [∀ i, Module.Finite ℂ (S i)]
    (h : ∀ i, Hit.TensorSection (δ i) π d σ deck F (grade i + 1))
    [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] {B : P.Base} (pin : Xmin.Pinned η B)
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (hs : K.HitDiamond h)
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg pin

set_option maxHeartbeats 2500000 in
theorem Slice.hitchin_D4 {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 3 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι (K.characteristicOf h) (K.hit_simple h hs) c Table.checked_D4 hdim tor :=
  characteristic_D4 pin hdim tor _ (K.hit_simple h hs) hg c hd

set_option maxHeartbeats 2500000 in
theorem Slice.hitchin_E6 {ι : Fin 6 ≃ B.support} (c : Xmin.Numbered B ι E6.table)
    (hd : 2 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι (K.characteristicOf h) (K.hit_simple h hs) c Table.checked_E6 hdim tor :=
  characteristic_E6 pin hdim tor _ (K.hit_simple h hs) hg c hd

set_option maxHeartbeats 2600000 in
theorem Slice.hitchin_triality {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 6 ∣ Nat.card Δ) :
    letI := Xmin.labelAction η c Table.checked_D4
    (∃ δ : Δ, ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = D4.swap t) ∧
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι (K.characteristicOf h) (K.hit_simple h hs) c Table.checked_D4 hdim tor :=
  characteristic_triality pin hdim tor _ (K.hit_simple h hs) hg c hd

end Liu1912.Cartan.Based.Kostant
