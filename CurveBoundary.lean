module

public import CurveModelProjection

/-! Positive and negative tests of the base compatibility condition. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.Boundary
open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "B" => Spec (CommRingCat.of ℂ)

/-- On the single point the extension theorem applies, including at the
generic stalk, which is itself a field. -/
theorem identity_extension :
    ∃! f : B ⟶ B, 𝟙 B ≫ f = 𝟙 B ∧ f ≫ 𝟙 B = 𝟙 B := by
  have hd : topologicalKrullDim B ≤ 1 :=
    (topologicalKrullDim_zero_of_discreteTopology B).trans zero_le_one
  have hi : DenseRange (𝟙 B : B ⟶ B) := fun y => subset_closure ⟨y, rfl⟩
  exact (model_projection (𝟙 B) (𝟙 B) hd (𝟙 B) (𝟙 B) hi rfl).2

/-- Conjugation acts trivially on the underlying topological space, but
cannot be the restriction of any extension over the identity of Spec ℂ. -/
theorem conjugation_no_extension :
    ¬ ∃ f : B ⟶ B, 𝟙 B ≫ f = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) ∧
      f ≫ 𝟙 B = 𝟙 B := by
  rintro ⟨f, h, hf⟩
  rw [Category.comp_id] at hf
  rw [Category.id_comp, hf, ← Spec.map_id] at h
  have he : Complex.I = starRingEnd ℂ Complex.I :=
    congrArg (fun k : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => k Complex.I) (Spec.map_injective h)
  have h' := congrArg Complex.im he
  simp only [Complex.conj_im, Complex.I_im] at h'
  have hlt : (-1 : ℝ) < 1 := (neg_lt_zero.mpr zero_lt_one).trans zero_lt_one
  exact hlt.ne h'.symm

end Liu1912.CurveScheme.Boundary
