module

public import CurveWeightedChange

/-! The affine pieces glue by the actual rescaling. A change of
frame preserves the scheme-theoretic fibre product. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

variable {A B C : CommRingCat.{0}} {h : invRing P ⟶ A} {k : invRing P ⟶ B}
    {f : A ⟶ B} {u : Bˣ}

variable [Finite P.weylGroup] (w : Weighted h k f u)

include w in
theorem Weighted.pushout :
    IsPushout f (left h) (left k) w.restrict := by
  refine IsPushout.mk' w.restrict_left.symm ?_ ?_
  · intro T a b e e'
    apply (product k).hom_ext e
    have hh := congrArg (fun m : pairRing h ⟶ T => right h ≫ m) e'
    rw [← Category.assoc, w.restrict_right, ← Category.assoc, w.restrict_right,
      dilate_post, dilate_post] at hh
    have eu : a (left k u.val) = b (left k u.val) :=
      congrArg (fun m : B ⟶ T => m u.val) e
    rw [eu] at hh
    have hh' := congrArg (fun m : sym M ⟶ T => dilate m (b (left k (u⁻¹).val))) hh
    rw [dilate_mul, dilate_mul, ← map_mul, ← map_mul, Units.inv_mul,
      map_one, map_one, dilate_one, dilate_one] at hh'
    exact hh'
  · intro T a b e
    have he : h ≫ f ≫ a = inclusion P ≫ right h ≫ b := by
      rw [e, ← Category.assoc, (product h).w, Category.assoc]
    let c := (product k).desc a _ (w.back a (right h ≫ b) he)
    have hc : left k ≫ c = a := (product k).inl_desc _ _ _
    have hc' : right k ≫ c = dilate (right h ≫ b) (a (u⁻¹).val) :=
      (product k).inr_desc _ _ _
    refine ⟨c, hc, (product h).hom_ext ?_ ?_⟩
    · rw [← Category.assoc, w.restrict_left, Category.assoc, hc, e]
    · have hu : c (left k u.val) = a u.val := congrArg (fun m : B ⟶ T => m u.val) hc
      rw [← Category.assoc, w.restrict_right, dilate_post, hc', dilate_mul, hu, ← map_mul,
        Units.mul_inv, map_one, dilate_one]

theorem restrict_id (e : Weighted h h (𝟙 A) 1) : e.restrict = 𝟙 _ := by
  apply (product h).hom_ext
  · rw [e.restrict_left, Category.id_comp, Category.comp_id]
  · rw [e.restrict_right, Units.val_one, map_one, dilate_one, Category.comp_id]

include w in
theorem Weighted.restrict_comp {l : invRing P ⟶ C} {g : B ⟶ C} {v y : Cˣ}
    (z : Weighted k l g v) (e : Weighted h l (f ≫ g) y)
    (hy : y.val = g u.val * v.val) :
    e.restrict = w.restrict ≫ z.restrict := by
  apply (product h).hom_ext
  · rw [e.restrict_left, ← Category.assoc (left h), w.restrict_left, Category.assoc,
      Category.assoc, z.restrict_left]
  · have hu : z.restrict (left k u.val) = left l (g u.val) :=
      congrArg (fun m : B ⟶ pairRing l => m u.val) z.restrict_left
    rw [e.restrict_right, ← Category.assoc (right h), w.restrict_right, dilate_post,
      z.restrict_right, dilate_mul, hu, hy, map_mul]

end Liu1912.Cartan.Based.PairGlue
