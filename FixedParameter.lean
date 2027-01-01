module

public import DiscInvariants
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Keep the base coordinate fixed (Liu v3, p. 383). Change only the upstairs parameter. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries

theorem unit_root {n : ℕ} (hn : 0 < n) (v : O) (hv : IsUnit v) :
    ∃ w : O, IsUnit w ∧ w ^ n = v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff v) hn
  have h0 : a ≠ 0 := by
    intro e
    exact (isUnit_iff_constantCoeff.mp hv).ne_zero (ha.symm.trans (by rw [e, zero_pow hn.ne']))
  let P := Polynomial.X ^ n - Polynomial.C v
  have hm : P.Monic := Polynomial.monic_X_pow_sub_C v hn.ne'
  have he : P.eval (C a) ∈ (Ideal.span {X} : Ideal O) := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [P, ha]
  have hu : IsUnit (P.derivative.eval (C a)) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    simp [P, Polynomial.derivative_X_pow, hn.ne', h0]
  obtain ⟨w, hw, _⟩ := HenselianRing.is_henselian P hm (C a) he
    (hu.map (Ideal.Quotient.mk _))
  have eq : w ^ n = v := by simpa [P, Polynomial.IsRoot, sub_eq_zero] using hw
  exact ⟨w, (isUnit_pow_iff hn.ne').mp (by rwa [eq]), eq⟩

theorem coordinate_of_span {n : ℕ} (hn : 0 < n) (f : O)
    (h : Ideal.span {f} = (Ideal.span {X} : Ideal O) ^ n) :
    ∃ e : O ≃+* O, e (X ^ n) = f ∧ ∀ z, e (C z) = C z := by
  rw [Ideal.span_singleton_pow, eq_comm, Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, hw, he⟩ := unit_root hn v.val v.isUnit
  have h0 : constantCoeff (X * w) = 0 := by simp
  have h1 : coeff 1 (X * w) ≠ 0 := by
    rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff]
    exact (isUnit_iff_constantCoeff.mp hw).ne_zero
  obtain ⟨e, hx, hc⟩ := disc_coordinate _ h0 h1
  exact ⟨e, by rw [map_pow, hx, mul_pow, he, hv], hc⟩

/-- A compatible parameter over a fixed t is unique up to sign. -/
theorem over_square (f : O →+* O) (h : ∀ a, f (discBaseChange a) = discBaseChange a) :
    f = RingHom.id O ∨ f = discTwist.toRingHom := by
  have hc (z : ℂ) : f (C z) = C z := by simpa only [discBaseChange_C] using h (C z)
  have hx := h X
  rw [discBaseChange_X, map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hx
  rcases hx with h1 | h2
  · exact Or.inl (disc_hom_ext hc h1 constantCoeff_X)
  · right
    apply disc_hom_ext (fun z => (hc z).trans (discTwist_C z).symm)
      (h2.trans discTwist_X.symm)
    change constantCoeff (discTwist X) = 0
    rw [discTwist_X, map_neg, constantCoeff_X, neg_zero]

/-- Compare two charts of the same upstairs ring on every power series. -/
theorem chart_choices {R : Type} [CommRing R] (f : O →+* R)
    (a b : R ≃+* O) (ha : ∀ t, a (f t) = discBaseChange t)
    (hb : ∀ t, b (f t) = discBaseChange t) :
    b = a ∨ b = a.trans discTwist := by
  have hh (t : O) : (a.symm.trans b).toRingHom (discBaseChange t) = discBaseChange t := by
    change b (a.symm (discBaseChange t)) = _
    rw [← ha, RingEquiv.symm_apply_apply, hb, ha]
  have he (x : R) : (a.symm.trans b).toRingHom (a x) = b x := by
    change b (a.symm (a x)) = b x
    rw [RingEquiv.symm_apply_apply]
  rcases over_square _ hh with H | H
  · exact Or.inl (RingEquiv.ext fun x => (he x).symm.trans (DFunLike.congr_fun H (a x)))
  · exact Or.inr (RingEquiv.ext fun x => (he x).symm.trans (DFunLike.congr_fun H (a x)))

end Liu1912.Curve
