module

public import CurveAllParameters
public import CurveSquareChange
public import CurveWithChart

/-! Every square root, including the other sign, gives its own
unique complex coordinate. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic Curve CurveSpec CurveQuotient

variable {X Y : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {f : Y ⟶ X}
    {y : Y} {t : completedAt (f y)} {s : Y ⟶ Y} {hs : s y = y}
    {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
    (C : BranchChart π f y t s hs d dc)

include C in
theorem BranchChart.other : BranchChart π f y t s hs d (dc.trans discTwist) := by
  refine ⟨C.base, ?_, C.parameter, ?_, ?_⟩
  · intro z
    rw [RingEquiv.trans_apply, C.above, discTwist_C]
  · intro a
    rw [RingEquiv.trans_apply, C.pull]
    exact (disc_fixed_iff _).mpr ⟨_, rfl⟩
  · intro a
    rw [RingEquiv.trans_apply, C.inertia, RingEquiv.trans_apply]

include C in
theorem BranchChart.choose_sign (v : completedAt y) (hv : stalkPull f y t = v ^ 2) :
    ∃! w : completedAt y ≃+* O, BranchChart π f y t s hs d w ∧ w v = PowerSeries.X := by
  obtain ⟨u, _, hu, _, _, roots⟩ := C.square
  rcases roots v hv with rfl | hv'
  · exact ⟨dc, ⟨C, hu⟩, fun w h => h.1.above.unique C.above h.2 hu⟩
  · subst v
    have h : (dc.trans discTwist) (-u) = PowerSeries.X := by
      rw [map_neg, RingEquiv.trans_apply, hu, discTwist_X, neg_neg]
    exact ⟨_, ⟨C.other, h⟩, fun w hw => hw.1.above.unique C.other.above hw.2 h⟩

include C in
theorem BranchChart.both_signs (v : completedAt y) (hv : stalkPull f y t = v ^ 2) :
    Irreducible v ∧ completedPull s hs v = -v ∧
    ∃! w : completedAt y ≃+* O, BranchChart π f y t s hs d w ∧ w v = PowerSeries.X ∧
      (w.trans discTwist) (-v) = PowerSeries.X := by
  obtain ⟨w, ⟨c, e⟩, _⟩ := C.choose_sign v hv
  refine ⟨(MulEquiv.irreducible_iff w).mp ?_, w.injective ?_, w, ⟨c, e, ?_⟩,
    fun w' h => h.1.above.unique c.above h.2.1 e⟩
  · rw [e]
    exact PowerSeries.irreducible_X
  · rw [c.inertia, map_neg, e, discTwist_X]
  · rw [map_neg, RingEquiv.trans_apply, e, discTwist_X, neg_neg]

end Liu1912.CurveScheme
