module

public import CurveSchemeChart

/-! A simple anti-invariant root is the square coordinate times the
pullback of a unique *base* unit. This keeps track of an arbitrary
chosen parameter and both signs for its square root. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme
open Quadratic PowerSeries

theorem parameter_of_order {z : O} (h : z.order = 1) : Irreducible z := by
  have hn : z ≠ 0 := fun e => by simp [e] at h
  have u : Associated (X : O) z := by
    refine ⟨Unit_of_divided_by_X_pow_order z, ?_⟩
    rw [Unit_of_divided_by_X_pow_order_nonzero hn]
    simpa only [h, ENat.toNat_one, pow_one] using (X_pow_order_mul_divXPowOrder (f := z))
  exact u.irreducible irreducible_X

variable {X Y : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {f : Y ⟶ X}
    {y : Y} {t : completedAt (f y)} {s : Y ⟶ Y} {hs : s y = y}
    {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
    (C : BranchChart π f y t s hs d dc)

include C in
theorem odd_unit (v : completedAt y) (hv : Irreducible v)
    (sign : completedPull s hs v = -v)
    (u : completedAt y) (sq : stalkPull f y t = u ^ 2) :
    ∃! b : completedAt (f y), IsUnit b ∧ v = u * stalkPull f y b := by
  obtain ⟨z, hz, _, _, hneg, uniq⟩ := C.square
  have hu : Irreducible u ∧ completedPull s hs u = -u := by
    rcases uniq u sq with rfl | rfl
    · exact ⟨hz, hneg⟩
    · exact ⟨(show Associated z (-z) from ⟨-1, by simp⟩).irreducible hz, by rw [map_neg, hneg]⟩
  have hnu := (hu.1.map dc).ne_zero
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.associated_of_irreducible O (hu.1.map dc) (hv.map dc)
  have hfix : discTwist w.val = w.val := by
    have e := congrArg discTwist hw
    rw [map_mul, ← C.inertia, ← C.inertia, hu.2, sign, map_neg, map_neg, neg_mul,
      neg_inj, ← hw] at e
    exact mul_left_cancel₀ hnu e
  obtain ⟨b, hb⟩ := (disc_fixed_iff _).mp hfix
  have hub : IsUnit b := by
    have h : IsUnit (discBaseChange b) := hb.symm ▸ w.isUnit
    rw [isUnit_iff_constantCoeff] at h ⊢
    exact (show constantCoeff (discBaseChange b) = constantCoeff b from
      constantCoeff_expand _ _ _) ▸ h
  refine ⟨d.symm b, ⟨hub.map _, dc.injective ?_⟩, fun c hc => d.injective ?_⟩
  · rw [map_mul, C.pull, RingEquiv.apply_symm_apply, hb, hw]
  · apply discBaseChange_injective
    apply mul_left_cancel₀ hnu
    rw [RingEquiv.apply_symm_apply, hb, hw, ← C.pull, ← map_mul, ← hc.2]

end Liu1912.Cartan
