module

public import CurveFieldPoint
public import Mathlib.FieldTheory.Galois.Infinite

/-! Galois descent of points on the generic cover. All geometric points
are obtained by actual deck transformations of a single embedding. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveGlobal Quadratic

section
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G E] [IsGaloisGroup G F E]

include G in
theorem unique_change (v w : E →+* Ω)
    (h : ∀ a, w (algebraMap F E a) = v (algebraMap F E a)) :
    ∃! g : G, ∀ z, w z = v (g • z) := by
  let _ := (v.comp (algebraMap F E)).toAlgebra
  have := IsGaloisGroup.finiteDimensional G F E
  have : SMulCommClass G F E := IsGaloisGroup.commutes
  have : FaithfulSMul G E := IsGaloisGroup.faithful F
  let u : E →ₐ[F] Ω := ⟨v, fun _ => rfl⟩
  let r (g : G) := u.comp (MulSemiringAction.toAlgHom F E g)
  have hi : Function.Injective r :=
    fun g k e => FaithfulSMul.eq_of_smul_eq_smul (α := E)
      fun z => v.injective (DFunLike.congr_fun e z)
  have hc := card_algHom_le_finrank F E Ω
  rw [← IsGaloisGroup.card_eq_finrank G F E] at hc
  have : Finite (E →ₐ[F] Ω) := Fintype.finite (minpoly.AlgHom.fintype F E Ω)
  obtain ⟨g, hg⟩ := (hi.bijective_of_nat_card_le hc).surjective (⟨w, h⟩ : E →ₐ[F] Ω)
  exact ⟨g, fun z => DFunLike.congr_fun hg.symm z,
    fun k hk => hi (AlgHom.ext fun z => (hk z).symm.trans (DFunLike.congr_fun hg.symm z))⟩

end

variable {B Ω : Type} [CommRing B] [Field Ω]
  [Algebra L Ω] [IsGalois L Ω]

theorem descend_point (h : B →+* Ω) (fixed : ∀ γ : Ω ≃ₐ[L] Ω, ∀ z, γ (h z) = h z) :
    ∃! b : B →+* L, ∀ z, algebraMap L Ω (b z) = h z := by
  have hh (z : B) : ∃ y : L, algebraMap L Ω y = h z :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (h z)).mpr fun γ => fixed γ z
  choose v hv using hh
  have inj := (algebraMap L Ω).injective
  let f : B →+* L :=
    { toFun := v
      map_one' := inj ((hv 1).trans ((map_one h).trans (map_one _).symm))
      map_zero' := inj ((hv 0).trans ((map_zero h).trans (map_zero _).symm))
      map_add' := fun x y => inj (by rw [hv, map_add, map_add, hv, hv])
      map_mul' := fun x y => inj (by rw [hv, map_mul, map_mul, hv, hv]) }
  exact ⟨f, hv, fun w hw => RingHom.ext fun x => inj ((hw x).trans (hv x).symm)⟩

section
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsFinite f] (hdim : topologicalKrullDim X = 1)
    {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (he : EtaleOrbit f ρ)

include π hdim hf he in
theorem geometric_lift {D : Type} [Field D] [IsAlgClosed D] (u : X.functionField →+* D) :
    ∃ v : Y.functionField →+* D, ∀ z, v (genericPull f z) = u z := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  have := galois_of_open π f hdim ρ hf he
  have := IsGaloisGroup.finiteDimensional G X.functionField Y.functionField
  let _ := u.toAlgebra
  let v : Y.functionField →ₐ[X.functionField] D := IsAlgClosed.lift
  exact ⟨v.toRingHom, v.commutes⟩

include π hdim hf he in
theorem geometric_orbit {D : Type} [Field D] (v w : Y.functionField →+* D)
    (h : ∀ z, w (genericPull f z) = v (genericPull f z)) :
    ∃! g : G, ∀ z, w z = v (genericPull (ρ g).asIso.hom z) := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  have := galois_of_open π f hdim ρ hf he
  have e (g : G) (z : Y.functionField) : g⁻¹ • z = genericPull (ρ g).asIso.hom z := by
    change genericPull (ρ g⁻¹).asIso.inv z = _
    rw [map_inv]
    rfl
  obtain ⟨g, hg, hu⟩ := unique_change (F := X.functionField) G v w h
  refine ⟨g⁻¹, fun z => ?_, fun k hk => ?_⟩
  · rw [← e, inv_inv, hg]
  · apply inv_injective
    rw [inv_inv]
    exact hu _ (fun z => by rw [e, hk])

end

end Liu1912.CurveScheme
