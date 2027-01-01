module

public import CurveHitAction

/-! The coefficient description of a degree n summand of Set-up 19.1(b).
We use a left action on Z. The pullback along z ↦ g z tests the
original section against l ∘ δ(g). -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

variable {X Z : Scheme.{0}} {Δ V : Type} [Group Δ] [AddCommGroup V] [Module ℂ V]

abbrev Coeff (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (V : Type) [AddCommGroup V] [Module ℂ V] (S : X.Opens) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  Module.Dual ℂ V →ₗ[ℂ] Γ(Z, d ⁻¹ᵁ S)

structure Component (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π)
    (n : ℕ) where
  coeff : ∀ x, Coeff π d V (F.U x)
  equiv : ∀ x a l, deckMap σ (stable_preimage σ d deck (F.U x)) a (coeff x l) =
    coeff x (l.comp (δ a).toLinearMap)
  weight : ∀ x y (S : X.Opens), IsAffineOpen S → ∀ (e : S ≤ F.U x) (f : S ≤ F.U y)
    (u : Γ(X, S)ˣ), DifferentialAtlas.read (F.frame y) f u.val = DifferentialAtlas.read (F.frame x) e 1 →
    ∀ l, res (d.preimage_mono f) (coeff y l) = (d.app S u.val) ^ n *
      res (d.preimage_mono e) (coeff x l)

end Liu1912.Cartan.Based.Hit
