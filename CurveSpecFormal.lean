module

public import CurveSpecStalk
public import CurveSource

/-! Regular functions on a formal fibre in Liu v3, Proposition 19.13, Step 2.
Every component is pulled back from the completed stalk of the quotient
along the actual morphism of spectra at its label. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory CurveScheme Fibre.Affine Quadratic
open scoped Pointwise

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A) [p.IsMaximal]

def completedOver [Algebra.IsIntegral A B] (c : p.primesOver B) :
    discAt c ≃+* completedAt (point c.val) := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  exact completed c.val

/-- Index formal functions by actual scheme points over p. -/
def formalFamily (E : Type) [CommRing E] [Algebra A E] [Algebra.IsIntegral A E] :
    (∀ q : p.primesOver E, discAt q) ≃+* (∀ z : Support p E, completedAt z.val) :=
  (RingEquiv.piCongrRight (fun q : p.primesOver E => completedOver p q)).trans
    (RingEquiv.piCongrLeft' (fun q : p.primesOver E => completedAt (point q.val)) (supportEquiv p E))

theorem formalFamily_apply [Algebra.IsIntegral A B]
    (a : ∀ q : p.primesOver B, discAt q) (c : p.primesOver B) :
    formalFamily p B a (supportEquiv p B c) = completedOver p c (a c) := rfl

theorem completedOver_apply [Algebra.IsIntegral A B] (c : p.primesOver B) (a : B) :
    completedOver p c (algebraMap B _ a) =
      algebraMap ((space B).presheaf.stalk (point c.val)) _ (germ c.val a) := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  exact completed_apply c.val a

theorem base_square [Algebra.IsIntegral A B] (c : p.primesOver B) :
    (completedPull (base A B) (base_point p c)).comp (completed p).toRingHom =
      (completedOver p c).toRingHom.comp
        (FormalMap.pull (algebraMap A B) (Curve.under_le p c)) := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  exact completed_square _ (base_point p c) (Curve.under_le p c)

variable (G : Type) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  {I : Type} [MulAction G I] (c : p.primesOver B)

local notation "D" => (invariant G A B I)

def evalOnSheet (j : I) :
    (∀ z : Support p D, completedAt z.val) →+* completedAt (point c.val) :=
  (completedPull (sheet G A B j) (sheet_point p G c j)).comp
    (Pi.evalRingHom _ (supportEquiv p D (image G p (c, j))))

variable [Module.Finite A B] [Finite I]

theorem sheet_square (j : I) :
    (completedPull (sheet G A B j) (sheet_point p G c j)).comp
      (completedOver p (image G p (c, j))).toRingHom =
    (completedOver p c).toRingHom.comp
      (FormalMap.pull (projection G j).toRingHom (p := (image G p (c, j)).val)
        (q := c.val) le_rfl) := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  have : (image G p (c, j)).val.IsMaximal := Fibre.Affine.isMaximal G p _
  exact completed_square _ (sheet_point p G c j) le_rfl

theorem evalOnSheet_apply (j : I) (a : ∀ q : p.primesOver D, discAt q) :
    evalOnSheet p G c j (formalFamily p D a) = completedOver p c
      (FormalMap.pull (projection G j).toRingHom (p := (image G p (c, j)).val)
        (q := c.val) le_rfl (a (image G p (c, j)))) :=
  DFunLike.congr_fun (sheet_square p G c j) (a (image G p (c, j)))

variable {n : ℕ} [MulAction G (Fin n)]

local notation "Q" => (invariant G A B (Fin n))

theorem onFormalFibre_eq (dc : discAt c ≃+* O) (j : Fin n)
    (a : ∀ q : p.primesOver Q, discAt q) :
    onFormalFibre G p c dc j a = (((completedOver p c).symm.trans dc)
      (evalOnSheet p G c j (formalFamily p Q a)) : L) := by
  rw [evalOnSheet_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

end Liu1912.CurveSpec
