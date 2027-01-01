module

public import CurveAuxiliary
public import CurveRootConjugate

/-! Lifts over a prescribed auxiliary point, not just a base point.
After the first lift, the conjugating element lies in the kernel of
the diagram action, so the second move keeps the auxiliary point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y Z : Scheme.{0}} {G Δ : Type} [Group G] [Group Δ]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] (ρ : G →* Aut Y)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (j : Y ⟶ Z) (d₀ : Z ⟶ X) (δ : G →* Δ) (onto : Function.Surjective δ) (σ : Δ →* Aut Z)
    (hj : j ≫ d₀ = f) (move : ∀ g, (ρ g).asIso.hom ≫ j = j ≫ (σ (δ g)).asIso.hom)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include hf onto hj move tor in
theorem choose_above (x : X) (hx : IsClosed {x}) (z : Z) (hz : d₀ z = x) :
    ∃ y : Y, f y = x ∧ j y = z := by
  obtain ⟨w, hw⟩ := f.surjective x
  have eq : d₀ (j w) = x := by rw [← Scheme.Hom.comp_apply, hj, hw]
  obtain ⟨u, hu, _⟩ := tor (j w) (eq.symm ▸ hx) z (hz.trans eq.symm)
  obtain ⟨g, rfl⟩ := onto u
  exact ⟨(ρ g).asIso.hom w, by rw [← Scheme.Hom.comp_apply, hf, hw],
    by rw [← Scheme.Hom.comp_apply, move, Scheme.Hom.comp_apply, hu]⟩

variable {r : ℕ} (simple : Fin r → G)
    (ker : δ.ker = Subgroup.closure (Set.range simple))
    (conj : ∀ {s t}, Table.IsReflection simple s → Table.IsReflection simple t →
      ∃ g ∈ Subgroup.closure (Set.range simple), g * s * g⁻¹ = t)

include hf onto hj move tor ker conj in
theorem choose_inertia (x : X) (hx : IsClosed {x}) (z : Z) (hz : d₀ z = x)
    (branch : ∀ y : Y, f y = x → ∃ s, Table.IsReflection simple s ∧ ExactInertia ρ y s)
    (t : G) (ht : Table.IsReflection simple t) :
    ∃ y : Y, f y = x ∧ j y = z ∧ ExactInertia ρ y t := by
  obtain ⟨w, hw, h⟩ := choose_above f ρ hf j d₀ δ onto σ hj move tor x hx z hz
  obtain ⟨s, hs, hin⟩ := branch w hw
  obtain ⟨g, hg, rfl⟩ := conj hs ht
  have e : δ g = 1 := show g ∈ δ.ker from ker.symm ▸ hg
  refine ⟨(ρ g).asIso.hom w, by rw [← Scheme.Hom.comp_apply, hf, hw], ?_, hin.move g⟩
  rw [← Scheme.Hom.comp_apply, move, Scheme.Hom.comp_apply, h, e, map_one]
  rfl

end Liu1912.Cartan
