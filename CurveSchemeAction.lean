module

public import CurveSchemeFibre
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-! A geometric deck action induces compatible actions on affine sections,
on the corresponding primes and on the function field. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Pointwise

variable {X Y : Scheme.{0}}

def pointPull (f : Y ⟶ X) {x : X} {y : Y} (h : f y = x) :
    X.presheaf.stalk x →+* Y.presheaf.stalk y :=
  ((X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ f.stalkMap y).hom

theorem pointPull_germ (f : Y ⟶ X) {x : X} {y : Y} (h : f y = x)
    {U : X.Opens} {V : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (hx : x ∈ U) (hy : y ∈ V) (a : Γ(X, U)) :
    pointPull f h (X.presheaf.germ U x hx a) =
      Y.presheaf.germ V y hy (f.appLE U V e a) := by
  subst x
  simp only [pointPull, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp, Scheme.Hom.appLE,
    CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]

theorem generic_image (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    [IrreducibleSpace X] [IrreducibleSpace Y] :
    f (genericPoint Y) = genericPoint X := by
  have h := (genericPoint_spec Y).image f.continuous
  rw [Set.image_univ, Set.range_eq_univ.mpr f.surjective, closure_univ] at h
  exact h.eq (genericPoint_spec X)

def genericPull (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    [IrreducibleSpace X] [IrreducibleSpace Y] : X.functionField →+* Y.functionField :=
  pointPull f (generic_image f)

theorem genericPull_apply (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    [IrreducibleSpace X] [IrreducibleSpace Y]
    {U : X.Opens} {V : Y.Opens} [Nonempty U] [Nonempty V]
    (e : V ≤ f ⁻¹ᵁ U) (a : Γ(X, U)) :
    genericPull f (algebraMap Γ(X, U) X.functionField a) =
      algebraMap Γ(Y, V) Y.functionField (f.appLE U V e a) :=
  pointPull_germ f (generic_image f) e
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))
    (((genericPoint_spec Y).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)) _

variable {G : Type} [Group G] (ρ : G →* Aut Y)
  {V : Y.Opens} (hv : ∀ g, V ≤ (ρ g).asIso.hom ⁻¹ᵁ V)

def deckMap (g : G) : Γ(Y, V) →+* Γ(Y, V) :=
  ((ρ g).asIso.hom.appLE V V (hv g)).hom

theorem appLE_congr {g k : Y ⟶ Y} (h : g = k) (h₁ : V ≤ g ⁻¹ᵁ V) (h₂ : V ≤ k ⁻¹ᵁ V) :
    (g.appLE V V h₁).hom = (k.appLE V V h₂).hom := by
  subst k
  rfl

theorem id_appLE (W : Y.Opens) : Scheme.Hom.appLE (𝟙 Y) W W le_rfl = 𝟙 Γ(Y, W) :=
  Scheme.Hom.appLE_eq_app (𝟙 Y) (U := W)

theorem deckMap_one : deckMap ρ hv 1 = RingHom.id Γ(Y, V) := by
  unfold deckMap
  rw [appLE_congr (k := 𝟙 Y) (by rw [map_one]; rfl) _ le_rfl, id_appLE]
  rfl

theorem deckMap_mul (g k : G) :
    deckMap ρ hv (g * k) = (deckMap ρ hv k).comp (deckMap ρ hv g) := by
  unfold deckMap
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr (by rw [map_mul]; rfl) _ _

/-- Left action on functions by pullback along the inverse deck transformation. -/
@[instance_reducible] def deckAction : MulSemiringAction G Γ(Y, V) where
  smul g := deckMap ρ hv g⁻¹
  smul_one g := map_one (deckMap ρ hv g⁻¹)
  smul_mul g := map_mul (deckMap ρ hv g⁻¹)
  smul_zero g := map_zero (deckMap ρ hv g⁻¹)
  smul_add g := map_add (deckMap ρ hv g⁻¹)
  one_smul a := by change deckMap ρ hv 1⁻¹ a = _; rw [inv_one, deckMap_one]; rfl
  mul_smul g k a := by
    change deckMap ρ hv (g * k)⁻¹ a = _
    rw [mul_inv_rev, deckMap_mul]
    rfl

theorem deck_prime (hV : IsAffineOpen V) (g : G) (y : V) :
    letI := deckAction ρ hv
    g • (hV.primeIdealOf y).asIdeal =
      (hV.primeIdealOf ⟨(ρ g).asIso.hom y.val, hv g y.property⟩).asIdeal := by
  let := deckAction ρ hv
  rw [← IsAffineOpen.comap_primeIdealOf_appLE (f := (ρ g).asIso.hom) V hV V hV (hv g)]
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  change deckMap ρ hv (g⁻¹)⁻¹ a ∈ _ ↔ _
  rw [inv_inv]
  rfl

theorem deck_stabilizer (hV : IsAffineOpen V) (g : G) (y : V) :
    letI := deckAction ρ hv
    g • (hV.primeIdealOf y).asIdeal = (hV.primeIdealOf y).asIdeal ↔
      (ρ g).asIso.hom y.val = y.val := by
  let := deckAction ρ hv
  rw [deck_prime ρ hv hV]
  constructor
  · intro h
    exact (hV.fromSpec_primeIdealOf _).symm.trans
      ((congrArg hV.fromSpec (PrimeSpectrum.ext h)).trans (hV.fromSpec_primeIdealOf _))
  · intro h
    exact congrArg (fun z => (hV.primeIdealOf z).asIdeal) (Subtype.ext h)

variable (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

include hf in
theorem stable_preimage (U : X.Opens) (g : G) :
    f ⁻¹ᵁ U ≤ (ρ g).asIso.hom ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro y hy
  change (f ((ρ g).asIso.hom y)) ∈ U
  rw [← Scheme.Hom.comp_apply, hf]
  exact hy

section
variable [IrreducibleSpace Y]

theorem genericPull_one : genericPull (𝟙 Y) = RingHom.id Y.functionField := by
  apply RingHom.ext
  intro a
  obtain ⟨U, hu, x, rfl⟩ := Y.presheaf.exists_germ_eq a
  rw [genericPull, pointPull_germ _ _ (V := U) le_rfl hu hu, id_appLE]
  rfl

theorem genericPull_comp (j k : Y ⟶ Y) [AlgebraicGeometry.Surjective j]
    [AlgebraicGeometry.Surjective k] :
    genericPull (j ≫ k) = (genericPull j).comp (genericPull k) := by
  apply RingHom.ext
  intro a
  obtain ⟨U, hu, x, rfl⟩ := Y.presheaf.exists_germ_eq a
  have hu' : genericPoint Y ∈ k ⁻¹ᵁ U := show k (genericPoint Y) ∈ U from
    by rw [generic_image]; exact hu
  have huu : genericPoint Y ∈ j ⁻¹ᵁ (k ⁻¹ᵁ U) := show j (genericPoint Y) ∈ k ⁻¹ᵁ U from
    by rw [generic_image]; exact hu'
  rw [RingHom.comp_apply, genericPull, genericPull, genericPull,
    pointPull_germ (j ≫ k) _ (V := j ⁻¹ᵁ (k ⁻¹ᵁ U)) le_rfl hu huu,
    pointPull_germ k _ le_rfl hu hu', pointPull_germ j _ le_rfl hu' huu]
  exact congrArg (fun l : Γ(Y, U) ⟶ Γ(Y, j ⁻¹ᵁ (k ⁻¹ᵁ U)) =>
    Y.presheaf.germ _ (genericPoint Y) huu (l x))
    (Scheme.Hom.appLE_comp_appLE j k U (k ⁻¹ᵁ U) (j ⁻¹ᵁ (k ⁻¹ᵁ U)) le_rfl le_rfl).symm

@[instance_reducible] def fieldAction : MulSemiringAction G Y.functionField where
  smul g := genericPull (ρ g).asIso.inv
  smul_one g := map_one (genericPull (ρ g).asIso.inv)
  smul_mul g := map_mul (genericPull (ρ g).asIso.inv)
  smul_zero g := map_zero (genericPull (ρ g).asIso.inv)
  smul_add g := map_add (genericPull (ρ g).asIso.inv)
  one_smul a := by
    change genericPull (ρ 1).asIso.inv a = _
    rw [map_one]
    exact DFunLike.congr_fun genericPull_one a
  mul_smul g k a := by
    change genericPull (ρ (g * k)).asIso.inv a = _
    rw [map_mul]
    exact DFunLike.congr_fun (genericPull_comp (ρ g).asIso.inv (ρ k).asIso.inv) a

theorem deck_generic [Nonempty V] (g : G) (a : Γ(Y, V)) :
    letI := deckAction ρ hv
    letI := fieldAction ρ
    algebraMap Γ(Y, V) Y.functionField (g • a) =
      g • algebraMap Γ(Y, V) Y.functionField a := by
  let := deckAction ρ hv
  let := fieldAction ρ
  change algebraMap Γ(Y, V) Y.functionField (deckMap ρ hv g⁻¹ a) =
    genericPull (ρ g).asIso.inv _
  have e := genericPull_apply (ρ g⁻¹).asIso.hom (hv g⁻¹) a
  have eq : genericPull (ρ g⁻¹).asIso.hom = genericPull (ρ g).asIso.inv := by rw [map_inv]; rfl
  rw [← eq]
  exact e.symm

end

/-- On a normal base the Galois condition descends from the generic point
to the section rings, with both actions obtained from the same deck maps. -/
theorem galois_sections [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hG : letI := (genericPull f).toAlgebra
          letI := fieldAction ρ
          IsGaloisGroup G X.functionField Y.functionField) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : IsGaloisGroup G X.functionField Y.functionField := hG
  have := nonempty_preimage f U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  have := normal_sections hU hnX
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  let _ := ((Y.germToFunctionField _).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Y.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have h := genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl a
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  have : SMulDistribClass G Γ(Y, f ⁻¹ᵁ U) Y.functionField := by
    constructor
    intro g b x
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', deck_generic ρ (stable_preimage ρ f hf U)]
  exact IsGaloisGroup.of_isFractionRing G _ _ X.functionField Y.functionField

end Liu1912.CurveScheme
