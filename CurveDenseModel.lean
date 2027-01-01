module

public import CurveRegularModel
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Compatibility of a separate connected finite etale cover with its
smooth proper model. The model map is given over the open immersion. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V : Scheme.{0}} {G : Type} [Group G] (f : Y ⟶ X) (U : X.Opens)

/-- The finite cover fills the entire preimage of the open in any separated model. -/
theorem identify_preimage [IsSeparated f]
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hc : i ≫ f = p ≫ U.ι) :
    ∃ e : V ≅ (f ⁻¹ᵁ U).toScheme,
      e.hom ≫ (f ⁻¹ᵁ U).ι = i ∧ e.hom ≫ (f ∣_ U) = p := by
  let j := (f ⁻¹ᵁ U).ι
  have hsub : Set.range i ⊆ Set.range j := by
    rw [show j = (f ⁻¹ᵁ U).ι from rfl, Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    change f (i v) ∈ U
    rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply]
    exact (p v).property
  let q := IsOpenImmersion.lift j i hsub
  have hq : q ≫ j = i := IsOpenImmersion.lift_fac _ _ _
  have hp : q ≫ (f ∣_ U) = p := by
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hq, hc]
  have : AlgebraicGeometry.IsFinite (q ≫ (f ∣_ U)) := by rw [hp]; infer_instance
  have := AlgebraicGeometry.IsFinite.of_comp q (f ∣_ U)
  have hd : Dense (Set.range q) := by
    apply (Dense.preimage hi j.isOpenEmbedding.isOpenMap).mono
    rintro z ⟨v, hv⟩
    refine ⟨v, j.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hq, hv]
  have : IsIso q := isIso_of_isOpenImmersion_of_opensRange_eq_top q
    (Opens.ext_iff.mpr (q.isClosedMap.isClosed_range.closure_eq.symm.trans hd.closure_eq))
  exact ⟨asIso q, hq, hp⟩

/-- Transport the action across the canonical identification, then extend it.
No surjectivity assumption is needed on the finite etale map. -/
theorem regular_cover_from_dense_open
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    [Smooth (f ≫ π)] [IsProper (f ≫ π)]
    (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [ConnectedSpace V]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hc : i ≫ f = p ≫ U.ι)
    (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z) :
    ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧
      RegularPart f ρ U := by
  have : IsProper f := IsProper.of_comp f π
  obtain ⟨e, he, hp⟩ := identify_preimage f U p i hi hc
  have hr : Set.range i = (f ⁻¹ᵁ U : Set Y) := by
    rw [← he, ← Scheme.Opens.range_ι]
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨e.hom v, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨v, rfl⟩ := e.hom.surjective z
      exact ⟨v, rfl⟩
  have hd : Dense (f ⁻¹ᵁ U : Set Y) := hr ▸ (show Dense (Set.range i) from hi)
  have hn := (connectedSpace_iff_univ.mp (inferInstanceAs (ConnectedSpace V))).image
    i i.continuous.continuousOn
  rw [Set.image_univ, hr] at hn
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have := integral_of_smooth_connected π hdim.le
  have : IsDominant f := by
    rw [isDominant_iff]
    apply ((p ≫ U.ι).isOpenMap.isOpen_range.dense (Set.range_nonempty _)).mono
    rw [← hc]
    exact fun _ ⟨v, h⟩ => ⟨i v, h⟩
  have het : Etale (f ∣_ U) := by
    have h : e.inv ≫ p = f ∣_ U := by rw [← hp, Iso.inv_hom_id_assoc]
    rw [← h]
    infer_instance
  let σ := (Aut.autMulEquivOfIso e).toMonoidHom.comp τ
  have hs (g : G) : e.hom ≫ (σ g).asIso.hom = (τ g).asIso.hom ≫ e.hom := by
    change e.hom ≫ (e.inv ≫ (τ g).asIso.hom ≫ e.hom) = _
    rw [Iso.hom_inv_id_assoc]
  have ht (g : G) : (σ g).asIso.hom ≫ (f ∣_ U) = f ∣_ U := by
    rw [← cancel_epi e.hom, ← Category.assoc, hs, Category.assoc, hp, hτ]
  have horbit (y : f ⁻¹ᵁ U) (hy : IsClosed {(f ∣_ U) y})
      (z : f ⁻¹ᵁ U) (hz : (f ∣_ U) z = (f ∣_ U) y) : ∃! g, (σ g).asIso.hom y = z := by
    obtain ⟨a, rfl⟩ := e.hom.surjective y
    obtain ⟨b, rfl⟩ := e.hom.surjective z
    rw [← Scheme.Hom.comp_apply, hp] at hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp] at hz
    obtain ⟨g, hg, huniq⟩ := tor a hy b hz
    have eq (k : G) : (σ k).asIso.hom (e.hom a) = e.hom b ↔ (τ k).asIso.hom a = b := by
      rw [← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply]
      exact e.hom.homeomorph.injective.eq_iff
    exact ⟨g, (eq g).mpr hg, fun k hk => huniq k ((eq k).mp hk)⟩
  obtain ⟨ρ, ⟨hf, hl, hr'⟩, huniq⟩ := extend_regular_cover f π hdim hdimY U hd hn
    (fun x _ => f.surjective x) het σ ht horbit
  refine ⟨ρ, ⟨hf, fun g => ?_, hr'⟩, fun μ hμ => huniq μ ⟨hμ.1, fun g => ?_, hμ.2.2⟩⟩
  · rw [← he, Category.assoc, hl, ← Category.assoc, hs, Category.assoc]
  · rw [← cancel_epi e.hom, ← Category.assoc, he, hμ.2.1, ← Category.assoc, hs,
      Category.assoc, he]

end Liu1912.CurveScheme
