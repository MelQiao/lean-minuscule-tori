module

public import CurveDiagramPull

/-! Descend a full-group invariant from the auxiliary curve without
choosing a local section of that curve. Invariance on the auxiliary
curve is detected by its pullback to the possibly disconnected V. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

theorem factor_injective {D A B : Type} [CommRing D] [CommRing A] [CommRing B]
    (j : A →+* B) (hj : Function.Injective j) (t : D →+* B)
    (h : ∀ b, ∃ a, j a = t b) : ∃! w : D →+* A, ∀ b, j (w b) = t b := by
  choose w hw using h
  exact ⟨{ toFun := w
           map_one' := hj (by rw [hw, map_one, map_one])
           map_zero' := hj (by rw [hw, map_zero, map_zero])
           map_add' := fun a b => hj (by rw [hw, map_add, map_add, hw, hw])
           map_mul' := fun a b => hj (by rw [hw, map_mul, map_mul, hw, hw]) },
         hw, fun u hu => RingHom.ext fun a => hj ((hu a).trans (hw a).symm)⟩

variable {X V Z : Scheme.{0}} {G Δ : Type} [Group G] [Group Δ]
    {q : V ⟶ X} {τ : G →* Aut V} {δ : G →* Δ} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (E : Auxiliary q τ δ d₀ σ) (S : X.Opens)
    (base : ∀ g, (τ g).asIso.hom ≫ q = q) (onto : Function.Surjective δ)
    [Etale q] [Etale d₀] [Nonempty V] [TopologicalSpace.NoetherianSpace V]
    [AlgebraicGeometry.IsIntegral Z]

include onto in
theorem Auxiliary.detect (b : Γ(Z, d₀ ⁻¹ᵁ S))
    (fix : ∀ g, deckMap τ (stable_preimage τ q base S) g (E.pull S b) = E.pull S b)
    (a : Δ) : deckMap σ (stable_preimage σ d₀ E.deck S) a b = b := by
  obtain ⟨g, rfl⟩ := onto a
  exact E.pull_injective S ((E.pull_move S base g b).trans (fix g))

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsFinite d₀]
    [AlgebraicGeometry.Surjective d₀] [Finite Δ]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include π hdim tor onto in
theorem Auxiliary.descend [Nonempty S] (hS : IsAffineOpen S)
    {D : Type} [CommRing D] (t : D →+* Γ(Z, d₀ ⁻¹ᵁ S))
    (fix : ∀ b g, deckMap τ (stable_preimage τ q base S) g (E.pull S (t b)) = E.pull S (t b)) :
    ∃! a : D →+* Γ(X, S), ∀ b, d₀.app S (a b) = t b := by
  have orbit : EtaleOrbit d₀ σ := ⟨S, hS, inferInstance, inferInstance, fun z _ => tor z⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant d₀
  apply factor_injective (d₀.app S).hom (d₀.app_injective S) t
  let _ := (d₀.app S).hom.toAlgebra
  let _ := deckAction σ (stable_preimage σ d₀ E.deck S)
  have := galois_sections σ d₀ E.deck hS (smooth_normal π hdim.le)
    (galois_of_open π d₀ hdim σ E.deck orbit)
  intro b
  exact Algebra.IsInvariant.isInvariant (A := Γ(X, S)) (G := Δ) (t b)
    fun g => E.detect S base onto (t b) (fix b) g⁻¹

end Liu1912.Cartan
