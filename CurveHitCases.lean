module

public import CurveHitSource

/-! The three cases of Set-up 19.1. For the third case the action
is checked on a transposition as well as the order-three diagram
symmetry. The lattice is the integral dual of the root lattice. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] {B : P.Base} (pin : Xmin.Pinned η B)
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d]
    [ConnectedSpace Z] [Etale d]
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (H : Section η π d σ deck F) (hs : H.simple)
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hg pin

set_option maxHeartbeats 2500000 in
theorem characteristic_D4 {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 3 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι H hs c Table.checked_D4 hdim tor :=
  ⟨Xmin.span_D4 c, Xmin.integral_D4 pin c hd, source_of_characteristic B ι tor H hs hg
    c Table.checked_D4 D4.localData (pin.diagram_D4 c hd) graph_D4 (hdim := hdim)⟩

set_option maxHeartbeats 2500000 in
theorem characteristic_E6 {ι : Fin 6 ≃ B.support} (c : Xmin.Numbered B ι E6.table)
    (hd : 2 ∣ Nat.card Δ) :
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι H hs c Table.checked_E6 hdim tor :=
  ⟨Xmin.span_E6 c, Xmin.integral_E6 pin c hd, source_of_characteristic B ι tor H hs hg
    c Table.checked_E6 E6.localData (pin.diagram_E6 c hd) graph_E6 (hdim := hdim)⟩

set_option maxHeartbeats 2600000 in
theorem characteristic_triality {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 6 ∣ Nat.card Δ) :
    letI := Xmin.labelAction η c Table.checked_D4
    (∃ δ : Δ, ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = D4.swap t) ∧
    Function.Surjective (Xmin.value P) ∧ Xmin.integralConclusion η ∧
    GeometricSource B ι H hs c Table.checked_D4 hdim tor := by
  obtain ⟨δ, he⟩ := pin.swap_D4 c hd
  exact ⟨⟨δ, Xmin.swap η c δ he⟩, characteristic_D4 pin hdim tor H hs hg c
    (dvd_trans (by decide : 3 ∣ 6) hd)⟩

end Liu1912.Cartan.Based.PairGlue
