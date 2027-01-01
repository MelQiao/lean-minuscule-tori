module

public import CurveSchemeAction
public import CurveGeneric
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A faithful deck group of the generic degree gives the Galois action
on the function field, hence on the whole inverse image of every affine open. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]

theorem generic_dominant : IsDominant (Y.fromSpecStalk (genericPoint Y)) := by
  constructor
  intro y
  have he : {genericPoint Y} ⊆ Set.range (Y.fromSpecStalk (genericPoint Y)) :=
    Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  exact closure_mono he (show y ∈ closure {genericPoint Y} by rw [genericPoint_spec Y]; trivial)

variable [AlgebraicGeometry.IsIntegral X]

theorem spec_generic (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] :
    Spec.map (CommRingCat.ofHom (genericPull f)) ≫ X.fromSpecStalk (genericPoint X) =
      Y.fromSpecStalk (genericPoint Y) ≫ f := by
  change Spec.map ((X.presheaf.stalkCongr (.of_eq (generic_image f).symm)).hom ≫
    f.stalkMap (genericPoint Y)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc]
  exact (congrArg (fun l => Spec.map (f.stalkMap (genericPoint Y)) ≫ l)
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq (generic_image f)))).trans
      (Scheme.SpecMap_stalkMap_fromSpecStalk f)

variable {G : Type} [Group G] (ρ : G →* Aut Y) (f : Y ⟶ X)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

include hf in
omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] in
theorem inv_over (g : G) : (ρ g).asIso.inv ≫ f = f := by
  simpa using hf g⁻¹

include hf in
omit [AlgebraicGeometry.IsIntegral X] in
theorem field_faithful [IsSeparated f] (hρ : Function.Injective ρ) :
    letI := fieldAction ρ
    FaithfulSMul G Y.functionField := by
  let := fieldAction ρ
  constructor
  intro a b h
  have eq : genericPull (ρ a).asIso.inv = genericPull (ρ b).asIso.inv := RingHom.ext h
  have := generic_dominant (Y := Y)
  have h' : (ρ a).asIso.inv = (ρ b).asIso.inv := by
    apply ext_of_isDominant_of_isSeparated f
      ((inv_over ρ f hf a).trans (inv_over ρ f hf b).symm) (Y.fromSpecStalk (genericPoint Y))
    rw [← spec_generic, ← spec_generic (ρ b).asIso.inv, eq]
  apply hρ
  apply Aut.ext
  exact congrArg Iso.symm (show (ρ a).asIso.symm = (ρ b).asIso.symm from Iso.ext h')

include hf in
theorem field_commutes [AlgebraicGeometry.Surjective f] :
    letI := (genericPull f).toAlgebra
    letI := fieldAction ρ
    SMulCommClass G X.functionField Y.functionField := by
  let := (genericPull f).toAlgebra
  let := fieldAction ρ
  constructor
  intro g a b
  have eq : (genericPull (ρ g).asIso.inv).comp (genericPull f) = genericPull f := by
    apply CommRingCat.hom_ext_iff.mp
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (genericPoint X))]
    change Spec.map (CommRingCat.ofHom (genericPull f) ≫
      CommRingCat.ofHom (genericPull (ρ g).asIso.inv)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, spec_generic f, ← Category.assoc,
      spec_generic, Category.assoc, inv_over ρ f hf]
    exact (spec_generic f).symm
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * (g • b)) (DFunLike.congr_fun eq a)

include hf in
theorem galois_of_degree [Finite G] [AlgebraicGeometry.IsFinite f]
    [AlgebraicGeometry.Surjective f] (hρ : Function.Injective ρ)
    (deg : letI := (genericPull f).toAlgebra
           Nat.card G = Module.finrank X.functionField Y.functionField) :
    letI := (genericPull f).toAlgebra
    letI := fieldAction ρ
    IsGaloisGroup G X.functionField Y.functionField := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  have : FaithfulSMul G Y.functionField := field_faithful ρ f hf hρ
  have : SMulCommClass G X.functionField Y.functionField := field_commutes ρ f hf
  exact Curve.galois_field_of_degree G _ _ deg

end Liu1912.CurveScheme
