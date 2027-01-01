module

public import FixedField
public import Mathlib.RingTheory.PowerSeries.Expand

/-! Completed local rings in the quadratic coordinate of Liu v3, pp. 371–372, 384.
Both discs use the same power series type. We linearize a nontrivial involution
fixing the constants on a complex formal disc.
Identifying a completed geometric stalk with a formal disc and completion of the
quotient with invariants are separate geometric steps. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Quadratic
open HahnSeries

abbrev O := PowerSeries ℂ

/-- The map on complete local rings, defined by substitution on power series. -/
def discBaseChange : O →+* O := (PowerSeries.expand 2 two_ne_zero).toRingHom

theorem discBaseChange_X : discBaseChange PowerSeries.X = PowerSeries.X ^ 2 :=
  PowerSeries.expand_X 2 two_ne_zero

theorem discBaseChange_C (z : ℂ) : discBaseChange (PowerSeries.C z) = PowerSeries.C z :=
  PowerSeries.expand_C 2 two_ne_zero z

theorem rescale_twice :
    (PowerSeries.rescale (-1 : ℂ)).comp (PowerSeries.rescale (-1)) = RingHom.id O := by
  rw [← PowerSeries.rescale_mul, neg_mul_neg, one_mul, PowerSeries.rescale_one]

def discTwist : O ≃+* O :=
  RingEquiv.ofRingHom _ _ rescale_twice rescale_twice

theorem discTwist_twice (f : O) : discTwist (discTwist f) = f :=
  DFunLike.congr_fun rescale_twice f

theorem discTwist_X : discTwist PowerSeries.X = -PowerSeries.X :=
  PowerSeries.rescale_neg_one_X (A := ℂ)

theorem coe_discTwist (f : O) : (discTwist f : L) = twist (f : L) := by
  apply HahnSeries.ext
  funext i
  change ((PowerSeries.rescale (-1 : ℂ) f : O) : L).coeff i = _
  rw [twist_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · rw [mul_zero]
  next h =>
    rw [PowerSeries.coeff_rescale, ← zpow_natCast, Int.natAbs_of_nonneg (le_of_not_gt h)]

theorem coe_discBaseChange (f : O) : (discBaseChange f : L) = baseChange (f : L) := by
  apply HahnSeries.ext
  funext i
  change ((PowerSeries.expand 2 two_ne_zero f : O) : L).coeff i = _
  by_cases h : Even i
  · obtain ⟨j, rfl⟩ := h
    rw [baseChange_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    by_cases hj : j < 0
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega), show (j + j).natAbs = 2 * j.natAbs by omega,
        PowerSeries.coeff_expand_mul]
  · rw [baseChange_coeff_of_not_even _ h, PowerSeries.coeff_coe]
    split
    · rfl
    next hi =>
      apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨k, hk⟩
      exact h ⟨k, by omega⟩

theorem discBaseChange_injective : Function.Injective discBaseChange := by
  intro f g h
  apply ofPowerSeries_injective (Γ := ℤ)
  apply baseChange_injective
  rw [← coe_discBaseChange, ← coe_discBaseChange, h]

theorem order_discBaseChange (f : O) : (discBaseChange f : L).order = 2 * (f : L).order := by
  rw [coe_discBaseChange, order_baseChange]

theorem order_coe_nonneg (f : O) : 0 ≤ (f : L).order := by
  by_contra! h
  have he : (f : L) = 0 := coeff_order_eq_zero.mp (by
    rw [PowerSeries.coeff_coe, ite_eq_left h])
  rw [he, order_zero] at h
  exact lt_irrefl _ h

theorem coe_iff_order_nonneg (x : L) : (∃ f : O, (f : L) = x) ↔ 0 ≤ x.order := by
  constructor
  · rintro ⟨f, rfl⟩
    exact order_coe_nonneg f
  · intro h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    exact ⟨PowerSeries.X ^ n * x.powerSeriesPart, LaurentSeries.X_order_mul_powerSeriesPart hn.symm⟩

/-- No ambiguity in extending the disc pullback to functions with poles. -/
theorem disc_pullback_unique (φ : L →+* L) (h : ∀ f : O, φ (f : L) = (discBaseChange f : L)) :
    φ = baseChange :=
  IsFractionRing.ringHom_ext (A := O) fun f => (h f).trans (coe_discBaseChange f)

theorem disc_fixed_iff (f : O) : discTwist f = f ↔ ∃ g : O, discBaseChange g = f := by
  rw [← (ofPowerSeries_injective (Γ := ℤ)).eq_iff, coe_discTwist, fixed_iff]
  constructor
  · rintro ⟨g, hg⟩
    have h : 0 ≤ g.order := by
      have hn := order_coe_nonneg f
      rw [← hg, order_baseChange] at hn
      omega
    obtain ⟨p, rfl⟩ := (coe_iff_order_nonneg g).mpr h
    exact ⟨p, ofPowerSeries_injective (Γ := ℤ) ((coe_discBaseChange p).trans hg)⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, (coe_discBaseChange g).symm⟩

theorem fixed_disc :
    RingHom.eqLocus discTwist.toRingHom (RingHom.id O) = discBaseChange.range := by
  apply SetLike.ext
  exact disc_fixed_iff

def fixedDiscEquiv : O ≃+* RingHom.eqLocus discTwist.toRingHom (RingHom.id O) :=
  (RingEquiv.ofLeftInverse (f := discBaseChange)
    (Function.leftInverse_invFun discBaseChange_injective)).trans
    (RingEquiv.subringCongr fixed_disc.symm)

theorem fixedDiscEquiv_apply (f : O) : (fixedDiscEquiv f : O) = discBaseChange f := rfl

/-- Use the trace and norm to obtain a monic equation over the base disc. -/
theorem discBaseChange_integral : discBaseChange.IsIntegral := by
  intro f
  obtain ⟨s, hs⟩ := (disc_fixed_iff (f + discTwist f)).mp (by
    rw [map_add, discTwist_twice, add_comm])
  obtain ⟨p, hp⟩ := (disc_fixed_iff (f * discTwist f)).mp (by
    rw [map_mul, discTwist_twice, mul_comm])
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C s * Polynomial.X - Polynomial.C p),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · apply lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
    exact max_lt (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide))
      (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hs, hp, pow_two, add_mul, mul_comm (discTwist f),
      add_sub_cancel_right, sub_self]

/-- The integral closure of the downstairs disc in the upstairs Laurent field
is exactly the upstairs disc. The map on the left uses the field embedding. -/
theorem disc_normalization (x : L) :
    (baseChange.comp (ofPowerSeries ℤ ℂ)).IsIntegralElem x ↔ ∃ f : O, (f : L) = x := by
  have h : baseChange.comp (ofPowerSeries ℤ ℂ) = (ofPowerSeries ℤ ℂ).comp discBaseChange :=
    RingHom.ext fun f => (coe_discBaseChange f).symm
  rw [h]
  constructor
  · intro hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) hx.of_comp
  · rintro ⟨f, rfl⟩
    exact (discBaseChange_integral f).map _

/-- For any local factor embedded over the base disc, the normalization
criterion agrees with regularity of the pulled-back Laurent series. -/
theorem integral_iff_pullback_regular {F : Type*} [Field F] (β : O →+* F) (i : F →+* L)
    (hi : i.comp β = baseChange.comp (ofPowerSeries ℤ ℂ)) (x : F) :
    β.IsIntegralElem x ↔ 0 ≤ (i x).order := by
  rw [← coe_iff_order_nonneg, ← disc_normalization, ← hi]
  exact (RingHom.IsIntegralElem.map_iff i.injective).symm

theorem order_coe_of_unit {f : O} (hf : IsUnit f) : (f : L).order = 0 := by
  apply le_antisymm _ (order_coe_nonneg f)
  apply order_le_of_coeff_ne_zero
  rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact (PowerSeries.isUnit_iff_constantCoeff.mp hf).ne_zero

/-- The nonzero hypothesis matters since HahnSeries.order assigns 0 to 0. -/
theorem disc_unit_iff {f : O} (hf : f ≠ 0) : IsUnit f ↔ (f : L).order = 0 := by
  refine ⟨order_coe_of_unit, fun h => ?_⟩
  have hn : (f : L) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hf
  have hc := mt coeff_order_eq_zero.mp hn
  rw [h, PowerSeries.coeff_coe, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff] at hc
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)

/-- Every uniformizer, including an arbitrary unit multiple of X, has order one. -/
theorem order_coe_parameter {f : O} (hf : Irreducible f) : (f : L).order = 1 := by
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible O
    PowerSeries.irreducible_X hf
  have hn : (v.val : L) ≠ 0 :=
    (map_ne_zero_iff _ ofPowerSeries_injective).mpr v.ne_zero
  rw [← hv, PowerSeries.coe_mul, PowerSeries.coe_X, order_mul (single_ne_zero one_ne_zero) hn,
    order_single one_ne_zero, order_coe_of_unit v.isUnit, add_zero]

theorem parameter_orders {f : O} (hf : Irreducible f) :
    (f : L).order = 1 ∧ (discTwist f : L).order = 1 ∧ (discBaseChange f : L).order = 2 := by
  have hn : (f : L) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hf.ne_zero
  rw [coe_discTwist, order_twist hn, order_discBaseChange, order_coe_parameter hf]
  simp

open PowerSeries

/-- Agreement at the parameter and on constants determines pullback.
Divisibility by every power of X replaces an extra continuity assumption. -/
theorem disc_hom_ext {p q : O →+* O} (hc : ∀ z, p (PowerSeries.C z) = q (PowerSeries.C z))
    (hx : p X = q X) (h0 : constantCoeff (q X) = 0) : p = q := by
  have hd (n : ℕ) (f : O) : X ^ n ∣ p f - q f := by
    induction n generalizing f with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      rw [eq_X_mul_shift_add_const f, map_add, map_add, hc, add_sub_add_right_eq_sub,
        map_mul, map_mul, hx, ← mul_sub, pow_succ']
      exact mul_dvd_mul (X_dvd_iff.mpr h0) (ih _)
  apply RingHom.ext
  intro f
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hd (n + 1) f) n (Nat.lt_succ_self n)

/-- Constants and the image of the parameter suffice on the completed ring. -/
theorem discBaseChange_unique (p : O →+* O) (hc : ∀ z, p (PowerSeries.C z) = PowerSeries.C z)
    (hx : p X = X ^ 2) : p = discBaseChange := by
  apply disc_hom_ext (fun z => (hc z).trans (discBaseChange_C z).symm)
    (hx.trans discBaseChange_X.symm)
  rw [discBaseChange_X, map_pow, constantCoeff_X, zero_pow two_ne_zero]

/-- Invertible change of parameter by formal composition. -/
theorem disc_coordinate (a : O) (h0 : constantCoeff a = 0) (h1 : PowerSeries.coeff 1 a ≠ 0) :
    ∃ e : O ≃+* O, e X = a ∧ ∀ z, e (PowerSeries.C z) = PowerSeries.C z := by
  let h := isUnit_iff_ne_zero.mpr h1
  let b := a.substInvOfIsUnit h
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero' h0
  have hb : HasSubst b := HasSubst.substInvOfIsUnit a h
  let p : O →+* O := (substAlgHom ha : O →ₐ[ℂ] O).toRingHom
  let q : O →+* O := (substAlgHom hb : O →ₐ[ℂ] O).toRingHom
  have hpq : p.comp q = RingHom.id O := by
    apply RingHom.ext
    intro f
    change (substAlgHom ha : O →ₐ[ℂ] O) ((substAlgHom hb : O →ₐ[ℂ] O) f) = f
    rw [coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply hb ha,
      subst_substInvOfIsUnit_left a h0 h, X_subst]
  have hqp : q.comp p = RingHom.id O := by
    apply RingHom.ext
    intro f
    change (substAlgHom hb : O →ₐ[ℂ] O) ((substAlgHom ha : O →ₐ[ℂ] O) f) = f
    rw [coe_substAlgHom, coe_substAlgHom, subst_comp_subst_apply ha hb,
      subst_substInvOfIsUnit_right a h0 h, X_subst]
  refine ⟨RingEquiv.ofRingHom p q hpq hqp, substAlgHom_X ha, fun z => ?_⟩
  exact (substAlgHom ha : O →ₐ[ℂ] O).commutes z

theorem discTwist_C (z : ℂ) : discTwist (PowerSeries.C z) = PowerSeries.C z :=
  (disc_fixed_iff _).mpr ⟨_, discBaseChange_C z⟩

theorem discTwist_ne_refl : discTwist ≠ RingEquiv.refl O := by
  intro h
  have he : discTwist X = X := DFunLike.congr_fun h X
  rw [discTwist_X] at he
  have hc := congrArg (PowerSeries.coeff 1) he
  rw [map_neg, coeff_X, ite_eq_left rfl] at hc
  exact one_ne_zero (neg_eq_self.mp hc)

/-- For a nonidentity involution, X + τX cannot be a parameter because it is
fixed. Thus X - τX has nonzero linear coefficient and is an odd parameter. -/
theorem linearize_disc (τ : O ≃+* O) (hc : ∀ z, τ (PowerSeries.C z) = PowerSeries.C z)
    (hs : ∀ f, τ (τ f) = f) (hne : τ ≠ RingEquiv.refl O) :
    ∃ e : O ≃+* O, (∀ z, e (PowerSeries.C z) = PowerSeries.C z) ∧
      ∀ f, τ (e f) = e (discTwist f) := by
  have h0 : constantCoeff (τ X) = 0 := by
    by_contra h
    have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
    apply (irreducible_X (R := ℂ)).not_isUnit
    simpa using hu.map τ.symm
  have hm : PowerSeries.coeff 1 (X - τ X) ≠ 0 := by
    intro hm
    rw [map_sub, sub_eq_zero, coeff_X, ite_eq_left rfl] at hm
    have hp : PowerSeries.coeff 1 (X + τ X) ≠ 0 := by
      rw [map_add, ← hm, coeff_X, ite_eq_left rfl]
      rw [one_add_one_eq_two]
      exact two_ne_zero
    have hp0 : constantCoeff (X + τ X) = 0 := by rw [map_add, constantCoeff_X, h0, add_zero]
    obtain ⟨e, he, hec⟩ := disc_coordinate _ hp0 hp
    have heq : τ.toRingHom.comp e.toRingHom = e.toRingHom := by
      apply disc_hom_ext
      · intro z
        change τ (e _) = e _
        rw [hec, hc]
      · change τ (e X) = e X
        rw [he, map_add, hs, add_comm]
      · change constantCoeff (e X) = 0
        rw [he, hp0]
    apply hne
    apply RingEquiv.ext
    intro f
    obtain ⟨g, rfl⟩ := e.surjective f
    exact DFunLike.congr_fun heq g
  have hm0 : constantCoeff (X - τ X) = 0 := by rw [map_sub, constantCoeff_X, h0, sub_zero]
  obtain ⟨e, he, hec⟩ := disc_coordinate _ hm0 hm
  have heq : τ.toRingHom.comp e.toRingHom = e.toRingHom.comp discTwist.toRingHom := by
    apply disc_hom_ext
    · intro z
      change τ (e _) = e (discTwist _)
      rw [discTwist_C, hec, hc]
    · change τ (e X) = e (discTwist X)
      rw [discTwist_X, map_neg, he, map_sub, hs, neg_sub]
    · change constantCoeff (e (discTwist X)) = 0
      rw [discTwist_X, map_neg, he, map_neg, hm0, neg_zero]
  exact ⟨e, hec, DFunLike.congr_fun heq⟩

/-- In any coordinate linearizing τ, invariants are precisely series in the
square of the new parameter, including equality of the actual pullbacks. -/
theorem invariants_in_coordinate {τ e : O ≃+* O} (he : ∀ f, τ (e f) = e (discTwist f))
    (f : O) : τ f = f ↔ ∃ g : O, e (discBaseChange g) = f := by
  obtain ⟨x, rfl⟩ := e.surjective f
  simp only [he, e.injective.eq_iff, disc_fixed_iff]

/-- Extend any change of coordinates on the disc to its fraction field. -/
def discLift (e : O ≃+* O) : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv e

theorem discLift_coe (e : O ≃+* O) (x : O) : discLift e (x : L) = (e x : L) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap e x

theorem linearize_laurent {τ e : O ≃+* O} (he : ∀ f, τ (e f) = e (discTwist f))
    (x : L) : discLift τ (discLift e x) = discLift e (twist x) := by
  have h : (discLift τ).toRingHom.comp (discLift e).toRingHom =
      (discLift e).toRingHom.comp twistEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := O)
    intro f
    change discLift τ (discLift e (f : L)) = discLift e (twist (f : L))
    rw [discLift_coe, discLift_coe, he, ← coe_discTwist, discLift_coe]
  exact DFunLike.congr_fun h x

theorem order_coe_equiv (e : O ≃+* O) (f : O) : (e f : L).order = (f : L).order := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hf irreducible_X
  obtain ⟨v, hv⟩ := hn.symm
  have hX : Irreducible (e X) := (MulEquiv.irreducible_iff e).mpr irreducible_X
  have hp (a b : O) (ha : Irreducible a) (hb : IsUnit b) :
      ((a ^ n * b : O) : L).order = n • (1 : ℤ) := by
    have hna : (a : L) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr ha.ne_zero
    have hnb : (b : L) ≠ 0 := (map_ne_zero_iff _ ofPowerSeries_injective).mpr hb.ne_zero
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, order_mul (pow_ne_zero _ hna) hnb,
      HahnSeries.order_pow,
      order_coe_parameter ha, order_coe_of_unit hb, add_zero]
  rw [← hv, map_mul, map_pow, hp _ _ hX (v.isUnit.map e), hp _ _ irreducible_X v.isUnit]

/-- This covers negative orders too. -/
theorem order_discLift (e : O ≃+* O) (x : L) : (discLift e x).order = x.order := by
  by_cases hx : x = 0
  · rw [hx, map_zero]
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective O x
  have hnb : (b : L) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have h : x * (b : L) = a := (div_eq_iff hnb).mp hab |>.symm
  have ht := congrArg (discLift e) h
  rw [map_mul, discLift_coe, discLift_coe] at ht
  have hn : (e b : L) ≠ 0 := by
    rw [← discLift_coe]
    exact (map_ne_zero_iff _ (discLift e).injective).mpr hnb
  apply add_right_cancel (b := (b : L).order)
  rw [← order_mul hx hnb, h]
  have hx' := (map_ne_zero_iff _ (discLift e).injective).mpr hx
  rw [← order_coe_equiv e b, ← order_mul hx' hn, ht, order_coe_equiv]

end Quadratic
end Liu1912
