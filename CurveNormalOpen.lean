module

public import CurveNormalModel
public import CurveGenericSection
public import CurveWeilField

/-! Normalize along V → U → X, with V finite over the open U.
By flat base change for this open immersion the normalization
recovers V over U. On the generic points the open immersion
contributes a field isomorphism. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Limits

variable {X V : Scheme.{0}} {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p]

section
variable [QuasiCompact U.ι]

theorem normalization_open : IsOpenImmersion (p ≫ U.ι).toNormalization := by
  let q := p ≫ U.ι
  let r := pullback.fst q U.ι
  let s := pullback.snd q U.ι
  let j := pullback.lift (𝟙 V) p (show 𝟙 V ≫ q = p ≫ U.ι by rw [Category.id_comp])
  have e : j ≫ r = 𝟙 V := pullback.lift_fst _ _ _
  have : IsIso r := ⟨j, by rw [← cancel_mono r, Category.assoc, e, Category.comp_id,
    Category.id_comp], e⟩
  have es : s = r ≫ p := (cancel_mono U.ι).mp
    ((pullback.condition (f := q) (g := U.ι)).symm.trans (Category.assoc r p U.ι).symm)
  have : AlgebraicGeometry.IsFinite s := by rw [es]; infer_instance
  have : IsOpenImmersion (r ≫ q.toNormalization) := by
    rw [← Scheme.Hom.toNormalization_normalizationPullback_fst]
    infer_instance
  rw [show (p ≫ U.ι).toNormalization = inv r ≫ r ≫ q.toNormalization by simp [q]]
  infer_instance

end

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral V]
    [AlgebraicGeometry.IsIntegral U.toScheme] [AlgebraicGeometry.Surjective p]

theorem normalization_field :
    ∃ hq : (p ≫ U.ι) (genericPoint V) = genericPoint X, (pointPull _ hq).Finite := by
  have hn : Nonempty U := ⟨p (genericPoint V)⟩
  have hU : U.ι (genericPoint U.toScheme) = genericPoint X := by
    have e := (genericPoint_spec U.toScheme).image U.ι.continuous
    rw [Set.image_univ, U.range_ι, (U.isOpen.dense (by simpa using hn)).closure_eq] at e
    exact e.eq (genericPoint_spec X)
  have hq : (p ≫ U.ι) (genericPoint V) = genericPoint X := by
    rw [Scheme.Hom.comp_apply, generic_image, hU]
  refine ⟨hq, ?_⟩
  have e : pointPull (p ≫ U.ι) hq =
      (genericPull p).comp (Cartan.componentField U.ι hU).toRingHom := by
    apply RingHom.ext
    intro z
    have hh := Cartan.point_square p U.ι (𝟙 V) (p ≫ U.ι) (Category.id_comp _).symm
      (generic_image p) hU rfl hq z
    change _ = genericPull (𝟙 V) (pointPull (p ≫ U.ι) hq z) at hh
    rw [genericPull_one] at hh
    exact hh.symm
  rw [e]
  exact (show (genericPull p).Finite from CurveWeilBase.finite_generic p).comp
    (RingHom.Finite.of_surjective _ (Cartan.componentField U.ι hU).surjective)

end Liu1912.CurveScheme
