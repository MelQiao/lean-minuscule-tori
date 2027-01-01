module

public import CurveLaurentMap

/-! Change the upper point by a deck transformation. The comparison is
one map of discs, common to all labels. Over a prescribed base
parameter it is the identity or the sign change in the ramified case. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Curve Quadratic

variable {X Y : Scheme.{0}} {x : X} {y z : Y}

theorem ComplexDisc.unique {π : X ⟶ Spec (.of ℂ)} {d e : completedAt x ≃+* O}
    (hd : ComplexDisc π x d) (he : ComplexDisc π x e)
    {t : completedAt x} (hdt : d t = PowerSeries.X) (het : e t = PowerSeries.X) : d = e := by
  have eq : (d.symm.trans e).toRingHom = RingHom.id O := by
    apply disc_hom_ext
    · intro a
      change e (d.symm _) = _
      rw [← hd, RingEquiv.symm_apply_apply, he, RingHom.id_apply, hd]
    · change e (d.symm _) = _
      rw [← hdt, RingEquiv.symm_apply_apply, het, RingHom.id_apply, hdt]
    · exact PowerSeries.constantCoeff_X
  apply RingEquiv.ext
  intro a
  exact (DFunLike.congr_fun eq (d a)).symm.trans (congrArg e (d.symm_apply_apply _))

variable (g : Y ≅ Y) (hg : g.hom y = z)
  (v : completedAt y ≃+* O) (w : completedAt z ≃+* O)

def changeAbove (hg : g.hom y = z) (v : completedAt y ≃+* O) (w : completedAt z ≃+* O) :
    O ≃+* O :=
  ((openPull g.hom hg).trans v).symm.trans w

theorem changeAbove_pull (a : completedAt z) :
    changeAbove g hg v w (v (completedPull g.hom hg a)) = w a :=
  congrArg w (((openPull g.hom hg).trans v).symm_apply_apply _)

variable (f : Y ⟶ X) (hf : g.hom ≫ f = f) (hy : f y = x) (hz : f z = x)
  (d e : completedAt x ≃+* O) (r : O →+* O)

include hf in
theorem changeAbove_base
    (hv : ∀ a, v (completedPull f hy a) = r (d a))
    (hw : ∀ a, w (completedPull f hz a) = r (e a)) (a : O) :
    changeAbove g hg v w (r a) = r ((d.symm.trans e) a) := by
  obtain ⟨b, rfl⟩ := d.surjective a
  rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, ← hv, ← hw,
    ← DFunLike.congr_fun (pull_comp f g.hom f hf hz hg hy) b,
    RingHom.comp_apply, changeAbove_pull]

include hf in
theorem changeAbove_ramified
    (hv : ∀ a, v (completedPull f hy a) = discBaseChange (d a))
    (hw : ∀ a, w (completedPull f hz a) = discBaseChange (d a)) :
    changeAbove g hg v w = RingEquiv.refl O ∨ changeAbove g hg v w = discTwist := by
  have h (a : O) : changeAbove g hg v w (discBaseChange a) = discBaseChange a := by
    rw [changeAbove_base g hg v w f hf hy hz d d discBaseChange hv hw,
      RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rcases over_square (changeAbove g hg v w).toRingHom h with e | e
  · exact Or.inl (RingEquiv.toRingHom_injective e)
  · exact Or.inr (RingEquiv.toRingHom_injective e)

include hf in
theorem changeAbove_ordinary (hv : ∀ a, v (completedPull f hy a) = d a)
    (hw : ∀ a, w (completedPull f hz a) = d a) :
    changeAbove g hg v w = RingEquiv.refl O := by
  apply RingEquiv.ext
  intro a
  exact (changeAbove_base g hg v w f hf hy hz d d (RingHom.id _) hv hw a).trans
    (d.apply_symm_apply a)

end Liu1912.CurveScheme
