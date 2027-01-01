module

public import CurveModelProjection
public import CurveDenseModel

/-! Integration check with the existing finite-cover API. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V : Scheme.{0}}

/-- The extended projection is finite and onto, and the original cover
identifies uniquely with the entire inverse image of the given open. -/
theorem projection_of_dense_cover (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
    (π : X ⟶ Spec (.of ℂ)) [IsProper π] [Smooth π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) (U : X.Opens)
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [ConnectedSpace V]
    (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
    (hp : p ≫ U.ι ≫ π = i ≫ σ) :
    topologicalKrullDim Y ≤ 1 ∧
    ∃! f : Y ⟶ X, i ≫ f = p ≫ U.ι ∧ f ≫ π = σ ∧
      AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f ∧
      ∃! e : V ≅ (f ⁻¹ᵁ U).toScheme, e.hom ≫ (f ⁻¹ᵁ U).ι = i ∧ e.hom ≫ (f ∣_ U) = p := by
  obtain ⟨hy, f, ⟨hc, hf⟩, hu⟩ :=
    model_projection σ π hdim.le (p ≫ U.ι) i hi ((Category.assoc _ _ _).trans hp)
  have : ConnectedSpace Y := by
    rw [connectedSpace_iff_univ, ← hi.closure_eq]
    exact (isConnected_range i.continuous).closure
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace σ).mp inferInstance
  have := integral_of_smooth_connected π hdim.le
  have := integral_of_smooth_connected σ hy
  have : IsProper (f ≫ π) := by rw [hf]; infer_instance
  have : IsDominant f := by
    rw [isDominant_iff]
    apply ((p ≫ U.ι).isOpenMap.isOpen_range.dense (Set.range_nonempty _)).mono
    rw [← hc]
    exact fun _ ⟨v, h⟩ => ⟨i v, h⟩
  obtain ⟨hfin, hsurj⟩ := finite_surjective_of_dominant π f hdim hy
  obtain ⟨e, he, he'⟩ := identify_preimage f U p i hi hc
  refine ⟨hy, f, ⟨hc, hf, hfin, hsurj, e, ⟨he, he'⟩, ?_⟩,
    fun g hg => hu g ⟨hg.1, hg.2.1⟩⟩
  intro d hd
  exact Iso.ext ((cancel_mono (f ⁻¹ᵁ U).ι).mp (hd.1.trans he.symm))

end Liu1912.CurveScheme
