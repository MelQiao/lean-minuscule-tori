module

public import CurveTensorScheme
public import CurveSpec

/-! A chart Spec D of a finite cover gives the same generic tensor product.
It need not be the entire inverse image of the chosen base open. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveTensor
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec
open scoped TensorProduct

variable {Y : Scheme.{0}} {D : Type} [CommRing D] (i : space D ⟶ Y) [IsOpenImmersion i]

/-- Functions on the affine chart viewed as sections on its image. -/
def chartIso : CommRingCat.of D ≅ Γ(Y, i ''ᵁ ⊤) :=
  (Scheme.ΓSpecIso (.of D)).symm ≪≫ (i.appIso ⊤).symm

theorem chartIso_fromSpec :
    Spec.map (chartIso i).hom ≫ i =
      ((isAffineOpen_top _).image_of_isOpenImmersion i).fromSpec := by
  rw [← cancel_epi (Spec.map (chartIso i).inv), ← Spec.map_comp_assoc,
    Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  dsimp only [chartIso, Iso.trans_inv, Iso.symm_inv]
  rw [Spec.map_comp_assoc, Scheme.Hom.appIso_hom',
    IsAffineOpen.SpecMap_appLE_fromSpec i _ (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

variable [Nontrivial D]

theorem chart_nonempty : Nonempty (i ''ᵁ ⊤) := by
  obtain ⟨z⟩ : Nonempty (space D) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  exact ⟨⟨i z, z, trivial, rfl⟩⟩

variable [AlgebraicGeometry.IsIntegral Y]

def chartPull : D →+* Y.functionField := by
  have := chart_nonempty i
  exact (algebraMap Γ(Y, i ''ᵁ ⊤) Y.functionField).comp (chartIso i).hom.hom

theorem chart_fractionRing :
    letI := (chartPull i).toAlgebra
    IsFractionRing D Y.functionField := by
  have := chart_nonempty i
  have := functionField_isFractionRing_of_isAffineOpen Y _
    ((isAffineOpen_top _).image_of_isOpenImmersion i)
  let _ := (chartPull i).toAlgebra
  exact IsFractionRing.of_ringEquiv_left (chartIso i).commRingCatIsoToRingEquiv fun _ => rfl

variable {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (f : Y ⟶ X)
  [AlgebraicGeometry.Surjective f] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
  [Algebra Γ(X, U) D] (hi : i ≫ f = base Γ(X, U) D ≫ hU.fromSpec)

include hi in
theorem chartPull_over (a : Γ(X, U)) :
    chartPull i (algebraMap Γ(X, U) D a) =
      genericPull f (algebraMap Γ(X, U) X.functionField a) := by
  have := chart_nonempty i
  have h : i ''ᵁ ⊤ ≤ f ⁻¹ᵁ U := by
    rintro _ ⟨z, _, rfl⟩
    change f (i z) ∈ U
    rw [← Scheme.Hom.comp_apply, hi, Scheme.Hom.comp_apply]
    exact (hU.isoSpec.inv _).2
  have eq : CommRingCat.ofHom (algebraMap Γ(X, U) D) ≫ (chartIso i).hom =
      f.appLE U (i ''ᵁ ⊤) h := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, Spec.map_comp_assoc,
      IsAffineOpen.SpecMap_appLE_fromSpec f hU ((isAffineOpen_top _).image_of_isOpenImmersion i)]
    change Spec.map (chartIso i).hom ≫ base Γ(X, U) D ≫ hU.fromSpec = _
    rw [← hi, ← Category.assoc, chartIso_fromSpec]
  rw [genericPull_apply f h]
  exact congrArg (algebraMap Γ(Y, i ''ᵁ ⊤) Y.functionField)
    (congrArg (fun l : Γ(X, U) ⟶ Γ(Y, i ''ᵁ ⊤) => l a) eq)

theorem chartPull_fromSpec {V : Y.Opens} [Nonempty V] (hV : IsAffineOpen V) :
    chartPull hV.fromSpec = algebraMap Γ(Y, V) Y.functionField := by
  have e : hV.fromSpec ≫ 𝟙 Y = base Γ(Y, V) Γ(Y, V) ≫ hV.fromSpec := by
    rw [Category.comp_id]
    change _ = Spec.map (𝟙 Γ(Y, V)) ≫ _
    rw [Spec.map_id, Category.id_comp]
  apply RingHom.ext
  intro a
  exact (chartPull_over hV.fromSpec (𝟙 Y) hV e a).trans (DFunLike.congr_fun genericPull_one _)

variable {D' : Type} [CommRing D'] [Nontrivial D'] (j : space D' ⟶ Y) [IsOpenImmersion j]

/-- The generic germ is unchanged by refining the affine chart. -/
theorem chartPull_naturality (φ : D →+* D') (e : j = Spec.map (CommRingCat.ofHom φ) ≫ i)
    (d : D) : chartPull j (φ d) = chartPull i d := by
  have := chart_nonempty i
  have hV := (isAffineOpen_top _).image_of_isOpenImmersion i
  let _ := (φ.comp (chartIso i).inv.hom).toAlgebra
  have he : j ≫ 𝟙 Y = base Γ(Y, i ''ᵁ ⊤) D' ≫ hV.fromSpec := by
    rw [Category.comp_id, e, ← chartIso_fromSpec i]
    change _ = Spec.map ((chartIso i).inv ≫ CommRingCat.ofHom φ) ≫ _
    rw [Spec.map_comp_assoc, ← Spec.map_comp_assoc (chartIso i).hom,
      Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  have h := chartPull_over j (𝟙 Y) hV he ((chartIso i).hom d)
  rw [genericPull_one] at h
  change chartPull j (φ ((chartIso i).inv ((chartIso i).hom d))) = _ at h
  rw [Iso.hom_inv_id_apply] at h
  exact h

include hi in
theorem chart_tower :
    letI := (chartPull i).toAlgebra
    letI := (basePull f U).toAlgebra
    IsScalarTower Γ(X, U) D Y.functionField := by
  let _ := (chartPull i).toAlgebra
  let _ := (basePull f U).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun a => (chartPull_over i f hU hi a).symm

variable [AlgebraicGeometry.IsFinite f]

include hi in
theorem chart_algebraic : Algebra.IsAlgebraic Γ(X, U) D := by
  let _ := (chartPull i).toAlgebra
  let _ := (basePull f U).toAlgebra
  have := chart_tower i f hU hi
  have := chart_fractionRing i
  have := algebraic_generic f hU
  exact Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom Γ(X, U) D Y.functionField)
    (IsFractionRing.injective D Y.functionField)

variable (K : Type) [CommRing K] [Algebra Γ(X, U) K] [Algebra X.functionField K]
  [IsScalarTower Γ(X, U) X.functionField K]

def chartEquiv :
    letI := (genericPull f).toAlgebra
    K ⊗[Γ(X, U)] D ≃ₐ[K] K ⊗[X.functionField] Y.functionField := by
  let _ := (genericPull f).toAlgebra
  let _ := (chartPull i).toAlgebra
  let _ := (basePull f U).toAlgebra
  have := field_tower f U
  have := chart_tower i f hU hi
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := chart_fractionRing i
  have := chart_algebraic i f hU hi
  exact fractionEquiv Γ(X, U) D X.functionField Y.functionField K

theorem chartEquiv_tmul (k : K) (d : D) :
    letI := (genericPull f).toAlgebra
    chartEquiv i f hU hi K (k ⊗ₜ[Γ(X, U)] d) = k ⊗ₜ[X.functionField] chartPull i d := by
  let _ := (genericPull f).toAlgebra
  let _ := (chartPull i).toAlgebra
  let _ := (basePull f U).toAlgebra
  have := field_tower f U
  have := chart_tower i f hU hi
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := chart_fractionRing i
  have := chart_algebraic i f hU hi
  exact fractionEquiv_tmul Γ(X, U) D X.functionField Y.functionField K k d

theorem chartEquiv_one_tmul (d : D) :
    letI := (genericPull f).toAlgebra
    chartEquiv i f hU hi K (1 ⊗ₜ[Γ(X, U)] d) = (1 : K) ⊗ₜ[X.functionField] chartPull i d :=
  chartEquiv_tmul i f hU hi K 1 d

/-- The comparison commutes with restriction to a second affine chart over U. -/
theorem chartEquiv_naturality [Algebra Γ(X, U) D']
    (hj : j ≫ f = base Γ(X, U) D' ≫ hU.fromSpec)
    (φ : D →ₐ[Γ(X, U)] D') (e : j = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ i)
    (z : K ⊗[Γ(X, U)] D) :
    letI := (genericPull f).toAlgebra
    chartEquiv j f hU hj K (Algebra.TensorProduct.map (AlgHom.id K K) φ z) =
      chartEquiv i f hU hi K z := by
  let _ := (genericPull f).toAlgebra
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul k d =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      chartEquiv_tmul j f hU hj K, chartEquiv_tmul i f hU hi K]
    exact congrArg (fun x => k ⊗ₜ[X.functionField] x)
      (chartPull_naturality i j φ.toRingHom e d)

end Liu1912.CurveTensor
