module

public import CurvePairTransition

/-! The diagram action on the characteristic together with the
action on linear functions determines compatible pullbacks on
the whole scheme of pairs. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

variable {A B C : CommRingCat.{0}} {h : invRing P ⟶ A} {k : invRing P ⟶ B}
    {f : A ⟶ B} {u : Bˣ}

def transform (g : P.Aut) : sym M ⟶ sym M := CommRingCat.ofHom (transport g).toRingHom

theorem transform_dilate (g : P.Aut) (t : sym M ⟶ A) (z : A) :
    transform g ≫ dilate t z = dilate (transform g ≫ t) z := by
  apply sym_ext
  · intro c
    rw [dilate_const, CommRingCat.comp_apply, CommRingCat.comp_apply]
    change dilate t z (transport g _) = t (transport g _)
    rw [AlgHom.commutes, dilate_const]
  · intro v
    rw [dilate_lin, CommRingCat.comp_apply, CommRingCat.comp_apply]
    change dilate t z (transport g (lin v)) = z * t (transport g (lin v))
    rw [lin, transport_linear, dilate_lin]

def Twisted (h : invRing P ⟶ A) (a : A ⟶ A) (g : P.Aut) : Prop :=
  ∀ b : weylRing P, a (h b) = h (onW g b)

variable {a : A ⟶ A} {g : P.Aut} (e : Twisted h a g)

include e in
theorem Twisted.square : h ≫ a ≫ left h = inclusion P ≫ transform g ≫ right h := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change left h (a (h b)) = right h ((onW g b).val)
  rw [e]
  exact congrArg (fun r : invRing P ⟶ pairRing h => r (onW g b)) (product h).w

def Twisted.lift : pairRing h ⟶ pairRing h :=
  (product h).desc (a ≫ left h) (transform g ≫ right h) e.square

theorem Twisted.lift_left : left h ≫ e.lift = a ≫ left h :=
  (product h).inl_desc _ _ _

theorem Twisted.lift_right : right h ≫ e.lift = transform g ≫ right h :=
  (product h).inr_desc _ _ _

theorem Twisted.lift_linear (v : M) :
    e.lift (right h (lin v)) = right h (lin (g.weightEquiv v)) := by
  have t := congrArg (fun r : sym M ⟶ pairRing h => r (lin v)) e.lift_right
  change _ = right h (transport g (lin v)) at t
  rw [lin, transport_linear] at t
  exact t

theorem lift_id (e : Twisted h (𝟙 A) 1) : e.lift = 𝟙 _ := by
  apply (product h).hom_ext
  · rw [e.lift_left, Category.id_comp, Category.comp_id]
  · rw [e.lift_right, transform, transport_one]
    simp

theorem Twisted.lift_comp {b : A ⟶ A} {v : P.Aut}
    (d : Twisted h b v) (m : Twisted h (a ≫ b) (v * g)) :
    m.lift = e.lift ≫ d.lift := by
  apply (product h).hom_ext
  · rw [m.lift_left, ← Category.assoc (left h), e.lift_left, Category.assoc, Category.assoc,
      d.lift_left]
  · rw [m.lift_right, ← Category.assoc (right h), e.lift_right, Category.assoc, d.lift_right,
      ← Category.assoc, show transform (v * g) = transform g ≫ transform v by
        rw [transform, transport_mul]; rfl]

theorem Twisted.lift_change [Finite P.weylGroup] {b : B ⟶ B}
    (d : Twisted k b g) (t : Weighted h k f u) (eq : f ≫ b = a ≫ f) (hu : b u.val = u.val) :
    t.restrict ≫ d.lift = e.lift ≫ t.restrict := by
  apply (product h).hom_ext
  · rw [← Category.assoc, t.restrict_left, ← Category.assoc (left h), e.lift_left,
      Category.assoc, d.lift_left, ← Category.assoc, eq, Category.assoc, Category.assoc,
      t.restrict_left]
  · have hb : d.lift (left k u.val) = left k u.val :=
      (show d.lift (left k u.val) = left k (b u.val) from
        congrArg (fun r : B ⟶ pairRing k => r u.val) d.lift_left).trans (congrArg _ hu)
    rw [← Category.assoc, t.restrict_right, dilate_post, hb, d.lift_right,
      ← Category.assoc (right h), e.lift_right, Category.assoc, t.restrict_right, transform_dilate]

end Liu1912.Cartan.Based.PairGlue
