module

public import CurveValues

/-! The quotient of the actual source by units of the formal neighbourhood.
The subgroup is specified without choosing any coordinates. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic

variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X} {E : Type} [CommRing E]
  (e : E ≃+* Meromorphic l x)

def includeUnits : Additive (Functions l x)ˣ →+ Additive Eˣ :=
  ((unitEquiv e).symm.toMonoidHom.comp
    (Units.map (regular l x).toMonoidHom)).toAdditive

def regularUnits : AddSubgroup (Additive Eˣ) := (includeUnits e).range

theorem mem_regularUnits (a : Additive Eˣ) :
    a ∈ regularUnits e ↔ ∃ r : (Functions l x)ˣ, regular l x r.val = e a.toMul.val := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.toMul, congrArg Units.val ((unitEquiv e).apply_symm_apply
      (Units.map (regular l x).toMonoidHom r.toMul)) |>.symm⟩
  · rintro ⟨r, hr⟩
    refine ⟨Additive.ofMul r, Additive.ext ?_⟩
    change (unitEquiv e).symm (Units.map (regular l x).toMonoidHom r) = a.toMul
    exact (unitEquiv e).symm_apply_eq.mpr (Units.ext hr)

variable [Finite (Points l x)] (v : ∀ z : Points l x, completedAt z.val ≃+* O)

def divisorMap : Additive Eˣ →+ Words (Points l x) :=
  AddMonoidHom.mk' (fun a => valuation e v a.toMul) (fun a b => valuation_mul e v a.toMul b.toMul)

theorem divisorMap_onto : Function.Surjective (divisorMap e v) :=
  (valuation_onto e v).comp Additive.toMul.surjective

theorem divisorMap_ker : (divisorMap e v).ker = regularUnits e := by
  apply SetLike.ext
  intro a
  rw [AddMonoidHom.mem_ker, mem_regularUnits]
  exact valuation_zero e v a.toMul

def moduloUnits : (Additive Eˣ ⧸ regularUnits e) ≃+ Words (Points l x) :=
  (QuotientAddGroup.quotientAddEquivOfEq (divisorMap_ker e v).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (divisorMap e v) (divisorMap_onto e v))

theorem moduloUnits_apply (a : Eˣ) :
    moduloUnits e v (QuotientAddGroup.mk' _ (Additive.ofMul a)) = valuation e v a := rfl

theorem moduloUnits_independent (w : ∀ z : Points l x, completedAt z.val ≃+* O) :
    moduloUnits e v = moduloUnits e w := by
  apply AddEquiv.ext
  intro z
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (regularUnits e) z
  exact valuation_independent e v w a.toMul

theorem same_divisor (a b : Eˣ) :
    valuation e v a = valuation e v b ↔
      ∃ r : (Functions l x)ˣ, regular l x r.val * e b.val = e a.val := by
  rw [← sub_eq_zero, ← show divisorMap e v (Additive.ofMul a - Additive.ofMul b) =
      valuation e v a - valuation e v b from map_sub _ _ _, ← AddMonoidHom.mem_ker,
    divisorMap_ker, mem_regularUnits]
  apply exists_congr
  intro r
  rw [← (b.isUnit.map e).mul_left_inj, ← map_mul]
  have h : (Additive.ofMul a - Additive.ofMul b).toMul.val * b.val = a.val :=
    congrArg Units.val (div_mul_cancel a b)
  rw [h]

end Liu1912.CurveFibre
