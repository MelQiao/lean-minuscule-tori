module

public import CurveDivisors

/-! Meromorphic functions on the punctured formal neighbourhood of a
finite fibre, indexed by its geometric support. No uniformizers occur
in the ring, its regular subring map, or the uniqueness theorem. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Curve Fibre.Affine Quadratic
open scoped Pointwise

variable {X Z : Scheme.{0}} (l : Z ⟶ X) (x : X)

abbrev Meromorphic := ∀ z : Points l x, FractionRing (completedAt z.val)

def regular : Functions l x →+* Meromorphic l x :=
  RingHom.pi fun z => (algebraMap (completedAt z.val) _).comp (Pi.evalRingHom _ z)

theorem numerator_denominator (a : Meromorphic l x) :
    ∃ r s : Functions l x, IsUnit (regular l x s) ∧ a * regular l x s = regular l x r := by
  choose v hv using fun z : Points l x =>
    IsLocalization.surj (nonZeroDivisors (completedAt z.val)) (a z)
  refine ⟨fun z => (v z).1, fun z => (v z).2.val, ?_, funext hv⟩
  exact Pi.isUnit_iff.mpr (fun z => IsLocalization.map_units _ (v z).2)

theorem regular_ext {R : Type} [CommRing R] {u v : Meromorphic l x →+* R}
    (h : ∀ r, u (regular l x r) = v (regular l x r)) : u = v := by
  apply RingHom.ext
  intro a
  obtain ⟨r, s, hs, e⟩ := numerator_denominator l x a
  apply (hs.map u).mul_right_cancel
  rw [← map_mul, e, h, h, ← map_mul, e]

variable {l x}
  {A D : Type} [CommRing A] [CommRing D] [Algebra A D] [Algebra ℂ D]
  {p : Ideal A} {F : Type} [Field F] [Algebra A F]
  (M : Model p F D) (e : p.primesOver D ≃ Points l x)
  (v : ∀ q, completedAt (e q).val ≃+* discAt q)

def factorEquiv (M : Model p F D) (e : p.primesOver D ≃ Points l x)
    (v : ∀ q, completedAt (e q).val ≃+* discAt q) :
    Meromorphic l x ≃+* (∀ q, M.F q) :=
  (RingEquiv.piCongrLeft' (fun z : Points l x => FractionRing (completedAt z.val)) e.symm).trans
    (RingEquiv.piCongrRight (fun q => IsFractionRing.ringEquivOfRingEquiv
      (K := FractionRing (completedAt (e q).val)) (L := M.F q) (v q)))

theorem factor_regular (a : Functions l x) :
    factorEquiv M e v (regular l x a) = M.regular (fun q => v q (a (e q))) :=
  funext (fun q => IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := FractionRing (completedAt (e q).val)) (L := M.F q) (v q) (a (e q)))


section
variable (w : Points l x) (d : completedAt w.val ≃+* O)

/-- Restrict to one point and write the meromorphic germ in its Laurent chart. -/
def series (w : Points l x) (d : completedAt w.val ≃+* O) : Meromorphic l x →+* L :=
  (IsFractionRing.ringEquivOfRingEquiv (K := FractionRing (completedAt w.val))
    (L := L) d).toRingHom.comp (Pi.evalRingHom _ w)

theorem series_regular (a : Functions l x) : series w d (regular l x a) = (d (a w) : L) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing (completedAt w.val))
    (L := L) d (a w)

theorem series_change (d' : completedAt w.val ≃+* O) (a : Meromorphic l x) :
    series w d' a = discLift (d.symm.trans d') (series w d a) := by
  have e : series w d' = (discLift (d.symm.trans d')).toRingHom.comp (series w d) := by
    apply regular_ext l x
    intro r
    rw [RingHom.comp_apply, series_regular, series_regular]
    change _ = discLift (d.symm.trans d') (d (r w) : L)
    rw [discLift_coe,
      RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact DFunLike.congr_fun e a

/-- Coordinate independence of the order, including for poles. -/
theorem series_order (d' : completedAt w.val ≃+* O) (a : Meromorphic l x) :
    (series w d' a).order = (series w d a).order := by
  rw [series_change w d d', order_discLift]

end

theorem factor_series (q : p.primesOver D) (a : Meromorphic l x) :
    series (e q) ((v q).trans (M.dy q)) a =
      CompletedOrder.fieldMap (M.F q) (M.dy q) (factorEquiv M e v a q) := by
  have h : series (e q) ((v q).trans (M.dy q)) =
      (CompletedOrder.fieldMap (M.F q) (M.dy q)).toRingHom.comp
        ((Pi.evalRingHom _ q).comp (factorEquiv M e v).toRingHom) := by
    apply regular_ext l x
    intro r
    rw [series_regular]
    change _ = CompletedOrder.fieldMap (M.F q) (M.dy q) (factorEquiv M e v (regular l x r) q)
    rw [factor_regular, Model.regular, CompletedOrder.fieldMap_apply, RingEquiv.trans_apply]
  exact DFunLike.congr_fun h a


end Liu1912.CurveFibre
