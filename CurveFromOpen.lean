module

public import CurveModelOpen

/-! From the two maps in Construction 19.3(1) to formal coordinates.
Start with the separate finite étale cover of U and the open immersion
into its chosen smooth proper model. No morphism Y → X is supplied. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
  (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  (hdim : topologicalKrullDim X = 1) (U : X.Opens)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [ConnectedSpace V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
  (hp : p ≫ U.ι ≫ π = i ≫ σ)
  (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)

include hdim hi hp hτ tor in
theorem model_of_open :
    topologicalKrullDim Y ≤ 1 ∧
    ∃! f : Y ⟶ X, i ≫ f = p ≫ U.ι ∧ f ≫ π = σ ∧
      AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
      (∃! e : V ≅ (f ⁻¹ᵁ U).toScheme, e.hom ≫ (f ⁻¹ᵁ U).ι = i ∧ e.hom ≫ (f ∣_ U) = p) ∧
      ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
        (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧ RegularPart f ρ U := by
  obtain ⟨hY, f, ⟨hc, hf, hfin, hon, he⟩, hu⟩ := projection_of_dense_cover σ π hdim U p i hi hp
  have : Smooth (f ≫ π) := hf.symm ▸ (inferInstanceAs (Smooth σ))
  have : IsProper (f ≫ π) := hf.symm ▸ (inferInstanceAs (IsProper σ))
  refine ⟨hY, f, ⟨hc, hf, hfin, hon, he, ?_⟩,
    fun g hg => hu g ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩⟩
  exact regular_cover_from_dense_open f U π hdim hY p i hi hc τ hτ tor

variable [Finite G]

include hdim hi hp hτ tor in
theorem parameters_from_open :
    ∃ (f : Y ⟶ X) (ρ : G →* Aut Y), i ≫ f = p ≫ U.ι ∧ f ≫ π = σ ∧
      (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧ RegularPart f ρ U ∧
      ∀ x : X, IsClosed {x} →
        (∃ y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
        ∀ (y : Y) (hy : f y = x) (t : completedAt x), Irreducible t →
        (x ∈ U → ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O),
          ComplexDisc π x d ∧ ComplexDisc σ y dc ∧ d t = PowerSeries.X ∧
          Irreducible (completedPull f hy t) ∧ dc (completedPull f hy t) = PowerSeries.X ∧
          ∀ a, dc (completedPull f hy a) = d a) ∧
        ∀ (s : G), s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
          x ∉ U ∧
          ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y),
            ComplexDisc π x d ∧ ComplexDisc σ y dc ∧ d t = PowerSeries.X ∧
            dc u = PowerSeries.X ∧ Irreducible u ∧ completedPull f hy t = u ^ 2 ∧
            completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
            (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
            (∀ z, dc (completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) z) = discTwist (dc z)) ∧
            ∀ w : completedAt y, completedPull f hy t = w ^ 2 → w = u ∨ w = -u := by
  obtain ⟨hY, f, ⟨hc, hf, _, hon, _, ρ, ⟨he, hi', H⟩, _⟩, _⟩ :=
    model_of_open σ π hdim U p i hi hp τ hτ tor
  refine ⟨f, ρ, hc, hf, he, hi', H, fun x hx => ⟨f.surjective x, exists_parameter π hdim x hx, ?_⟩⟩
  subst σ
  intro y hy t ht
  have triv (hu : x ∈ U) (g : G) (hg : (ρ g).asIso.hom y = y) : g = 1 := by
    apply (H.orbit y (hy.symm ▸ hu) (hy.symm ▸ hx) y rfl).unique hg
    rw [map_one]
    rfl
  exact ⟨fun hu => H.ordinary π hdim hY he hx y hy t ht (triv hu),
    fun s hs h => ⟨fun hu => hs (triv hu s ((h s).mpr (.inr rfl))),
      H.square π hdim hY he hx y hy t ht s hs h⟩⟩

end Liu1912.CurveScheme
