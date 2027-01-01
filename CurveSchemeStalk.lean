module

public import CurveScheme
public import FormalMap

/-! The completion at an affine closed point agrees with completion of
the actual stalk. The comparison intertwines the pullbacks on every
function, including formal parameters not represented by global sections. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory AdicCompletion IsLocalRing

section
open IsLocalization.AtPrime
variable {A : Type} [CommRing A] (p : Ideal A) [p.IsMaximal]
  (S : Type) [CommRing S] [Algebra A S] [IsLocalization.AtPrime S p] [IsLocalRing S]

local notation "m" => (maximalIdeal S)

theorem localization_le : p ≤ (maximalIdeal S).comap (algebraMap A S) :=
  (under_maximalIdeal S p).ge

theorem local_eval (a : AdicCompletion p A) (n : ℕ) :
    evalₐ m n (FormalMap.pull (algebraMap A S) (localization_le p S) a) =
      equivQuotMaximalIdealPow p S n (evalₐ p n a) := by
  rw [FormalMap.pull_eval]
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalₐ p n a)
  rw [← hx, Ideal.quotientMap_mk, equivQuotMaximalIdealPow_apply_mk]

def inverseLevel (n : ℕ) : AdicCompletion m S →+* A ⧸ p ^ n :=
  (equivQuotMaximalIdealPow p S n).symm.toRingEquiv.toRingHom.comp (evalₐ m n).toRingHom

theorem inverseCompatible {i j : ℕ} (h : i ≤ j) :
    (Ideal.Quotient.factorPow p h).comp (inverseLevel p S j) = inverseLevel p S i := by
  apply RingHom.ext
  intro a
  apply (equivQuotMaximalIdealPow p S i).injective
  have comm (x : A ⧸ p ^ j) :
      equivQuotMaximalIdealPow p S i (Ideal.Quotient.factorPow p h x) =
        Ideal.Quotient.factorPow m h (equivQuotMaximalIdealPow p S j x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [RingHom.comp_apply, comm]
  change Ideal.Quotient.factorPow m h (equivQuotMaximalIdealPow p S j
    ((equivQuotMaximalIdealPow p S j).symm (evalₐ m j a))) =
      equivQuotMaximalIdealPow p S i ((equivQuotMaximalIdealPow p S i).symm (evalₐ m i a))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  obtain ⟨a, rfl⟩ := mk_surjective m S a
  rw [evalₐ_mk, evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk m h a

def completionLocalization : AdicCompletion p A ≃+* AdicCompletion m S := by
  refine RingEquiv.ofBijective (FormalMap.pull (algebraMap A S) (localization_le p S)) ⟨?_, ?_⟩
  · intro a b he
    refine ext_evalₐ fun n => (equivQuotMaximalIdealPow p S n).injective ?_
    rw [← local_eval, ← local_eval, he]
  · intro b
    refine ⟨liftRingHom p _ (inverseCompatible p S) b, ext_evalₐ fun n => ?_⟩
    rw [local_eval, evalₐ_liftRingHom _ _ (inverseCompatible p S)]
    exact (equivQuotMaximalIdealPow p S n).apply_symm_apply (evalₐ m n b)

end

variable {X Y : Scheme.{0}} {U : X.Opens}

abbrev completedAt (x : X) := AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

def sectionToStalk (hU : IsAffineOpen U) (x : U) [(hU.primeIdealOf x).asIdeal.IsMaximal] :
    AdicCompletion (hU.primeIdealOf x).asIdeal Γ(X, U) ≃+* completedAt (x : X) := by
  have := hU.isLocalization_stalk x
  exact completionLocalization (hU.primeIdealOf x).asIdeal (X.presheaf.stalk x)

theorem sectionToStalk_apply (hU : IsAffineOpen U) (x : U)
    [(hU.primeIdealOf x).asIdeal.IsMaximal] (a : Γ(X, U)) :
    sectionToStalk hU x (algebraMap Γ(X, U) _ a) =
      algebraMap (X.presheaf.stalk x) _ (X.presheaf.germ U x x.2 a) := by
  have := hU.isLocalization_stalk x
  exact FormalMap.pull_affine _ (localization_le (hU.primeIdealOf x).asIdeal
    (X.presheaf.stalk x)) a

def stalkPull (f : Y ⟶ X) (y : Y) : completedAt (f y) →+* completedAt y :=
  FormalMap.pull (f.stalkMap y).hom
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (f.stalkMap y).hom))

theorem comap_point (f : Y ⟶ X) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (y : Y) (hy : f y ∈ U) :
    (hU.primeIdealOf ⟨f y, hy⟩).asIdeal =
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal.comap (f.app U).hom := by
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := y) U hU _ hV le_rfl hy
  rw [Scheme.Hom.appLE_eq_app] at h
  exact congrArg PrimeSpectrum.asIdeal h.symm

/-- The geometric map of completed local rings and the map on the
affine completions form a commuting square. -/
theorem pull_square (f : Y ⟶ X) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (y : Y) (hy : f y ∈ U) [(hU.primeIdealOf ⟨f y, hy⟩).asIdeal.IsMaximal]
    [(hV.primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal] :
    (stalkPull f y).comp (sectionToStalk hU ⟨f y, hy⟩).toRingHom =
      (sectionToStalk hV ⟨y, hy⟩).toRingHom.comp
        (FormalMap.pull (f.app U).hom (comap_point f hU hV y hy).le) := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (f y)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨f y, hy⟩
  let _ : Algebra Γ(Y, f ⁻¹ᵁ U) (Y.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨f y, hy⟩
  have := hV.isLocalization_stalk ⟨y, hy⟩
  apply RingHom.ext
  intro r
  obtain ⟨a, rfl⟩ := mk_surjective _ _ r
  apply ext_evalₐ
  intro n
  change evalₐ _ n (stalkPull f y (FormalMap.pull _
    (localization_le _ (X.presheaf.stalk (f y))) _)) =
    evalₐ _ n (FormalMap.pull _ (localization_le _ (Y.presheaf.stalk y))
      (FormalMap.pull (f.app U).hom (comap_point f hU hV y hy).le _))
  rw [stalkPull, FormalMap.pull_eval, FormalMap.pull_eval, FormalMap.pull_eval,
    FormalMap.pull_eval, evalₐ_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (f.germ_stalkMap_apply U y hy (a.val n))

end Liu1912.CurveScheme
