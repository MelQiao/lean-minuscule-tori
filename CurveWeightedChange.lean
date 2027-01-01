module

public import CurveDilation
public import Mathlib.Algebra.Category.Ring.Constructions

/-! The affine pair equations on two trivializations. Inverting
a frame change also recovers every point over a test ring, even
when the change of base is not flat. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

variable {A B C : CommRingCat.{0}} {h : invRing P ⟶ A} {k : invRing P ⟶ B}
    {f : A ⟶ B} {u : Bˣ}

def Weighted (h : invRing P ⟶ A) (k : invRing P ⟶ B) (f : A ⟶ B) (u : Bˣ) : Prop :=
  ∀ (n : ℕ) (b : weylRing P), Degree n b.val → f (h b) = u.val ^ n * k b

variable [Finite P.weylGroup] (w : Weighted h k f u)

include w in
theorem Weighted.change (l : B ⟶ C) (t : sym M ⟶ C) :
    h ≫ f ≫ l = inclusion P ≫ dilate t (l u.val) ↔ k ≫ l = inclusion P ≫ t := by
  constructor
  · intro e
    apply CommRingCat.hom_ext
    apply invariant_ext
    intro n b hb
    change l (k b) = t b.val
    have eq := congrArg (fun m : invRing P ⟶ C => m b) e
    change l (f (h b)) = dilate t (l u.val) b.val at eq
    rw [w n b hb, map_mul, map_pow, dilate_degree _ _ hb] at eq
    exact ((u.isUnit.map l.hom).pow n).mul_left_cancel eq
  · intro e
    apply CommRingCat.hom_ext
    apply invariant_ext
    intro n b hb
    have eq : l (k b) = t b.val := congrArg (fun m : invRing P ⟶ C => m b) e
    change l (f (h b)) = dilate t (l u.val) b.val
    rw [w n b hb, map_mul, map_pow, eq, dilate_degree _ _ hb]

include w in
theorem Weighted.back (l : B ⟶ C) (t : sym M ⟶ C)
    (e : h ≫ f ≫ l = inclusion P ≫ t) :
    k ≫ l = inclusion P ≫ dilate t (l (u⁻¹).val) := by
  apply (w.change l _).mp
  rw [dilate_mul, ← map_mul, Units.mul_inv, map_one, dilate_one]
  exact e

abbrev pairRing (h : invRing P ⟶ A) := pushout h (inclusion P)
abbrev left (h : invRing P ⟶ A) : A ⟶ pairRing h := pushout.inl _ _
abbrev right (h : invRing P ⟶ A) : sym M ⟶ pairRing h := pushout.inr _ _

omit [Finite P.weylGroup] in
theorem product (h : invRing P ⟶ A) :
    IsPushout h (inclusion P) (left h) (right h) := IsPushout.of_hasPushout _ _

def Weighted.restrict : pairRing h ⟶ pairRing k :=
  (product h).desc (f ≫ left k) (dilate (right k) (left k u.val))
    ((w.change _ _).mpr (product k).w)

include w in
theorem Weighted.restrict_left : left h ≫ w.restrict = f ≫ left k :=
  (product h).inl_desc _ _ _

include w in
theorem Weighted.restrict_right :
    right h ≫ w.restrict = dilate (right k) (left k u.val) :=
  (product h).inr_desc _ _ _

end Liu1912.Cartan.Based.PairGlue
