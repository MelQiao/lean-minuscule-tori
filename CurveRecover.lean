module

public import CurveMonodromy
public import CurveParameter

/-! Uniqueness and recovery. The centre and the sign of the upper
chart are determined by the specified generic point, not just up to
an unspecified automorphism of the Laurent field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries AdicCompletion IsLocalRing CompletedFibre

theorem disc_complete : IsAdicComplete (maximalIdeal O) O := by
  rw [(irreducible_X (R := ℂ)).maximalIdeal_eq]
  infer_instance

variable {A B : Type} [CommRing A] [CommRing B]

/-- Extension to all formal functions, with uniqueness from the affine values. -/
theorem extend_disc [IsNoetherianRing A] (p : Ideal A) (a : A →+* O)
    (ha : p ≤ (maximalIdeal O).comap a) :
    ∃! v : AdicCompletion p A →+* O, ∀ z, v (algebraMap A _ z) = a z := by
  have := disc_complete
  let e := ofAlgEquiv (maximalIdeal O)
  refine ⟨e.symm.toRingEquiv.toRingHom.comp (FormalMap.pull a ha), fun z => ?_, ?_⟩
  · rw [RingHom.comp_apply, FormalMap.pull_affine]
    exact e.symm_apply_apply _
  intro w hw
  have he : e.toRingEquiv.toRingHom.comp w = FormalMap.pull a ha := by
    apply FormalMap.unique
    intro z
    rw [RingHom.comp_apply, hw]
    rfl
  rw [← he]
  exact RingHom.ext (fun z => (e.symm_apply_apply (w z)).symm)

variable [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Module.IsTorsionFree A B] (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0)
  (c : p.primesOver B) (d : AdicCompletion p A ≃+* O)
  (v : B →+* O) (hv : v.comp (algebraMap A B) = discBaseChange.comp (chartMap p d))
  (hc : c.val = (maximalIdeal O).comap v)

include hc hv in
theorem extend_over_base :
    ∃! w : AdicCompletion c.val B →+* O,
      (∀ z, w (algebraMap B _ z) = v z) ∧
      w.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom := by
  obtain ⟨w, hw, hu⟩ := extend_disc c.val v hc.le
  have h : p ≤ (maximalIdeal O).comap (v.comp (algebraMap A B)) := by
    rw [← Ideal.comap_comap, ← hc]
    exact under_le p c
  have un := extend_disc p (v.comp (algebraMap A B)) h
  refine ⟨w, ⟨hw, un.unique ?_ ?_⟩, fun a ha => hu a ha.1⟩
  · intro z
    rw [RingHom.comp_apply, baseMap_apply, hw]
    rfl
  · intro z
    exact DFunLike.congr_fun hv.symm z

include hv hc in
theorem realize_point (dc : AdicCompletion c.val B ≃+* O)
    (hdc : dc.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom) :
    ∃! e : AdicCompletion c.val B ≃+* O, (e = dc ∨ e = dc.trans discTwist) ∧
      (∀ z, e (algebraMap B _ z) = v z) ∧
      e.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom := by
  obtain ⟨w, ⟨hw, hw'⟩, hu⟩ := extend_over_base p hp c d v hv hc
  have fix (z : O) : (w.comp dc.symm.toRingHom) (discBaseChange z) = discBaseChange z := by
    obtain ⟨x, rfl⟩ := d.surjective z
    have he : dc (baseMap p B hp c x) = discBaseChange (d x) := DFunLike.congr_fun hdc x
    change w (dc.symm _) = _
    rw [← he, RingEquiv.symm_apply_apply, he]
    exact DFunLike.congr_fun hw' x
  have hh : w = dc.toRingHom ∨ w = (dc.trans discTwist).toRingHom := by
    have h (x) : (w.comp dc.symm.toRingHom) (dc x) = w x :=
      congrArg w (dc.symm_apply_apply _)
    rcases over_square _ fix with h' | h'
    · exact .inl (RingHom.ext fun x => (h x).symm.trans (DFunLike.congr_fun h' _))
    · exact .inr (RingHom.ext fun x => (h x).symm.trans (DFunLike.congr_fun h' _))
  have aux (e : AdicCompletion c.val B ≃+* O) (he : e = dc ∨ e = dc.trans discTwist)
      (hw₀ : w = e.toRingHom) :
      (e = dc ∨ e = dc.trans discTwist) ∧ (∀ z, e (algebraMap B _ z) = v z) ∧
        e.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom :=
    ⟨he, by subst w; exact hw, by subst w; exact hw'⟩
  rcases hh with e | e
  · exact ⟨dc, aux dc (.inl rfl) e,
      fun r hr => RingEquiv.toRingHom_injective ((hu r.toRingHom hr.2).trans e)⟩
  · exact ⟨dc.trans discTwist, aux _ (.inr rfl) e,
      fun r hr => RingEquiv.toRingHom_injective ((hu r.toRingHom hr.2).trans e)⟩

end Liu1912.Curve
