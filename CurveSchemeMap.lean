module

public import CurveSchemeAction
public import CurveParameter

/-! Completed pullback along maps of pointed schemes. This includes the
stabilizer action, for which the source and target point are the same. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory IsLocalRing AdicCompletion
open scoped Pointwise

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {x : X} {y : Y}

theorem local_pointPull (h : f y = x) : IsLocalHom (pointPull f h) := by
  subst x
  simp only [pointPull, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  infer_instance

def completedPull (h : f y = x) : completedAt x →+* completedAt y :=
  let _ := local_pointPull f h
  FormalMap.pull (pointPull f h)
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (pointPull f h)))

theorem completedPull_rfl :
    completedPull f (rfl : f y = f y) = stalkPull f y := by
  have he : pointPull f (rfl : f y = f y) = (f.stalkMap y).hom := by
    simp only [pointPull, TopCat.Presheaf.stalkCongr_hom,
      TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  simp only [completedPull, he, stalkPull]

variable {U : X.Opens} {V : Y.Opens}

theorem pointed_square (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (a : U) (b : V) (e : V ≤ f ⁻¹ᵁ U) (h : f b.val = a.val)
    [(hU.primeIdealOf a).asIdeal.IsMaximal] [(hV.primeIdealOf b).asIdeal.IsMaximal]
    (le : (hU.primeIdealOf a).asIdeal ≤ (hV.primeIdealOf b).asIdeal.comap (f.appLE U V e).hom) :
    (completedPull f h).comp (sectionToStalk hU a).toRingHom =
      (sectionToStalk hV b).toRingHom.comp (FormalMap.pull (f.appLE U V e).hom le) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk a.val) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf a
  let _ : Algebra Γ(Y, V) (Y.presheaf.stalk b.val) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf b
  have := hU.isLocalization_stalk a
  have := hV.isLocalization_stalk b
  apply RingHom.ext
  intro r
  obtain ⟨z, rfl⟩ := mk_surjective _ _ r
  apply ext_evalₐ
  intro n
  change evalₐ _ n (completedPull f h (FormalMap.pull _
    (localization_le _ (X.presheaf.stalk a.val)) _)) =
    evalₐ _ n (FormalMap.pull _ (localization_le _ (Y.presheaf.stalk b.val))
      (FormalMap.pull (f.appLE U V e).hom le _))
  rw [completedPull, FormalMap.pull_eval, FormalMap.pull_eval, FormalMap.pull_eval,
    FormalMap.pull_eval, evalₐ_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (pointPull_germ f h e a.property b.property (z.val n))

variable {G : Type} [Group G] (ρ : G →* Aut Y)
  (hv : ∀ g, V ≤ (ρ g).asIso.hom ⁻¹ᵁ V) (hV : IsAffineOpen V)

theorem deck_square [IsNoetherianRing Γ(Y, V)]
    (g : G) (a b : V) (h : (ρ g).asIso.hom b.val = a.val)
    [(hV.primeIdealOf a).asIdeal.IsMaximal] [(hV.primeIdealOf b).asIdeal.IsMaximal]
    (P : AdicCompletion (hV.primeIdealOf a).asIdeal Γ(Y, V) →+*
      AdicCompletion (hV.primeIdealOf b).asIdeal Γ(Y, V))
    (hP : letI := deckAction ρ hv
          ∀ x : Γ(Y, V), P (algebraMap Γ(Y, V) _ x) = algebraMap Γ(Y, V) _ (g⁻¹ • x)) :
    (completedPull (ρ g).asIso.hom h).comp (sectionToStalk hV a).toRingHom =
      (sectionToStalk hV b).toRingHom.comp P := by
  have ha : a = ⟨(ρ g).asIso.hom b.val, hv g b.property⟩ := Subtype.ext h.symm
  have le : (hV.primeIdealOf a).asIdeal ≤
      (hV.primeIdealOf b).asIdeal.comap ((ρ g).asIso.hom.appLE V V (hv g)).hom := by
    rw [ha]
    exact (congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE
      (f := (ρ g).asIso.hom) (x := b.val) V hV V hV (hv g) b.property).symm).le
  rw [pointed_square _ hV hV a b (hv g) h le]
  congr 1
  symm
  apply FormalMap.unique
  intro x
  rw [hP]
  change algebraMap Γ(Y, V) _ (deckMap ρ hv (g⁻¹)⁻¹ x) = _
  rw [inv_inv]
  rfl

end Liu1912.CurveScheme
