module

public import CurveConstruction

/-! All three cases of Set-up 19.1. Only the numbering of the
geometric base, faithfulness and preservation of the base by Δ,
and the order of Δ are required for the finite checks. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] (B : P.Base) (pin : Xmin.Pinned η B)
    {X Y V Z : Scheme.{0}} (πY : Y ⟶ Spec (.of ℂ)) [Smooth πY] [IsProper πY]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [Nonempty U]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ πY)
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀]
    [ConnectedSpace Z] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : CanonicalFamily η π (deck_over p τ hτ) E U)
    (hpairs : H.fibreProducts) (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)

include hi hp hpairs hg pin

set_option maxHeartbeats 2500000 in
theorem source_D4 {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 3 ∣ Nat.card Δ) :
    SourceComparison η B ι πY π p i τ hτ E H c Table.checked_D4 hdim auxTor :=
  source_of_construction η B ι πY π hdim p i hi hp τ hτ auxTor E H hpairs hg
    c Table.checked_D4 D4.localData (pin.diagram_D4 c hd) graph_D4

set_option maxHeartbeats 2500000 in
theorem source_E6 {ι : Fin 6 ≃ B.support} (c : Xmin.Numbered B ι E6.table)
    (hd : 2 ∣ Nat.card Δ) :
    SourceComparison η B ι πY π p i τ hτ E H c Table.checked_E6 hdim auxTor :=
  source_of_construction η B ι πY π hdim p i hi hp τ hτ auxTor E H hpairs hg
    c Table.checked_E6 E6.localData (pin.diagram_E6 c hd) graph_E6

set_option maxHeartbeats 2600000 in
theorem source_triality {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (hd : 6 ∣ Nat.card Δ) :
    letI := Xmin.labelAction η c Table.checked_D4
    (∃ δ : Δ, ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = D4.swap t) ∧
    SourceComparison η B ι πY π p i τ hτ E H c Table.checked_D4 hdim auxTor := by
  obtain ⟨δ, he⟩ := pin.swap_D4 c hd
  exact ⟨⟨δ, Xmin.swap η c δ he⟩, source_D4 η B pin πY π hdim p i hi hp τ hτ auxTor E H
    hpairs hg c (dvd_trans (by decide : 3 ∣ 6) hd)⟩

end Liu1912.Cartan.Based
