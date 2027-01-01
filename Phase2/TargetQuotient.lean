module

public import TargetPoints
public import TargetLattice

/-! The geometric unit subgroup is defined by *all* morphisms to Gₘ.
The quotient is formed before choosing the coordinate comparison. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open Coalgebra WithConv Quadratic Branch
open scoped TensorProduct
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} {b : Branch T}

section
variable {D : Type} [Field D] [Algebra D Ω] {A : Type} [CommRing A] [Bialgebra D A]
  {P : Type} [AddGroup P] (ev : P → (A →ₐ[D] D))
  (mul : ∀ p q, ev (p + q) = (toConv (ev p) * toConv (ev q)).ofConv)

abbrev Preserves : Prop := ∀ p q, ev (p + q) =
  (toConv (ev p) * toConv (ev q)).ofConv

def evaluateGeometric (χ : Character Ω (Ω ⊗[D] A)) (p : P) : Ω :=
  extendPoint Ω (ev p) (χ (.single 1 1))

include mul in
theorem evaluateGeometric_add (χ : Character Ω (Ω ⊗[D] A)) (p q : P) :
    evaluateGeometric ev χ (p + q) = evaluateGeometric ev χ p * evaluateGeometric ev χ q := by
  unfold evaluateGeometric
  rw [mul, extendPoint_mul]
  exact groupLike_product _ _
    ((AddMonoidAlgebra.isGroupLikeElem_single_one (R := Ω) (A := Ω) (1 : ℤ)).map χ)

include mul in
theorem evaluateGeometric_zero (χ : Character Ω (Ω ⊗[D] A)) :
    evaluateGeometric ev χ 0 = 1 := by
  have hn : evaluateGeometric ev χ 0 ≠ 0 := by
    exact ((((Group.isUnit (Multiplicative.ofAdd (1 : ℤ))).map (AddMonoidAlgebra.of Ω ℤ)).map χ).map
      (extendPoint Ω (ev 0))).ne_zero
  have he := evaluateGeometric_add ev mul χ 0 0
  rw [zero_add] at he
  exact mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)

def unitSubgroup :
    AddSubgroup P where
  carrier := {p | unitTest V (ev p)}
  zero_mem' := by
    intro χ
    change V.valuation (evaluateGeometric ev χ 0) = 1
    rw [evaluateGeometric_zero ev mul, map_one]
  add_mem' := by
    intro p q hp hq χ
    change V.valuation (evaluateGeometric ev χ (p + q)) = 1
    rw [evaluateGeometric_add ev mul, map_mul, show V.valuation (evaluateGeometric ev χ p) = 1 from hp χ,
      show V.valuation (evaluateGeometric ev χ q) = 1 from hq χ, one_mul]
  neg_mem' := by
    intro p hp χ
    have h := congrArg V.valuation (evaluateGeometric_add ev mul χ (-p) p)
    rw [neg_add_cancel, evaluateGeometric_zero ev mul, map_one, map_mul,
      show V.valuation (evaluateGeometric ev χ p) = 1 from hp χ, mul_one] at h
    exact h.symm

end

def directUnits (D : Type) [Field D] [Algebra D Ω] (A : Type)
    [CommRing A] [HopfAlgebra D A] : AddSubgroup (Points D A) :=
  unitSubgroup V (points D A) (fun _ _ => rfl)

variable [Algebra L Ω] (hv : Dominates V)

section
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
variable {A : Type} [CommRing A] [HopfAlgebra K A] [IsCocomm K A]
  (e : AddMonoidAlgebra L (characters T) ≃ₐc[L] Split A)
  (action : ∀ χ, tau A (e (mon _ χ)) = e (mon _ (b.act χ)))

def splitPoint (p : Points K A) : Split A →ₐ[L] L :=
  extendPoint L p.toMul.ofConv

omit [IsCocomm K A] in
theorem splitPoint_eq (p : Points K A) :
    splitPoint p = Quadratic.extend (points K A p) := by
  apply Algebra.TensorProduct.ext'
  intro l x
  rw [splitPoint, extendPoint_pure, extend_pure]
  rfl

omit [IsCocomm K A] in
theorem splitPoint_add : Preserves (D := L) (A := Split A) (P := Points K A) splitPoint :=
  fun p q => extendPoint_mul (D := K) (A := A) (Ω := L) p.toMul q.toMul

def ramifiedUnits (V : ValuationSubring Ω) (A : Type) [CommRing A] [HopfAlgebra K A] :
    AddSubgroup (Points K A) :=
  unitSubgroup V (D := L) (A := Split A) (P := Points K A) splitPoint splitPoint_add

omit [IsCocomm K A] in
theorem ramified_condition (p : Points K A) :
    p ∈ ramifiedUnits V A ↔ GeometricUnit V (A := Split A)
      (splitPoint p) := Iff.rfl

theorem ramified_model (p : Points K A) :
    p ∈ (ramified e action).integral ↔
      ∀ χ, (splitPoint p (e (mon _ χ))).order = 0 := by
  rw [splitPoint_eq]
  rfl

omit [IsCocomm K A] in
include hv in
theorem split_unit_test (p : Points K A) :
    GeometricUnit V (A := Split A) (splitPoint p) ↔
      ∀ χ, (splitPoint p (e (mon _ χ))).order = 0 := by
  have h := geometric_unit_iff V hv (A := Split A) (M := characters T) e (splitPoint p)
  exact h

include hv in
theorem ramified_integral :
    ramifiedUnits V A = (ramified e action).integral := by
  exact SetLike.ext fun p => (ramified_condition V p).trans
    ((split_unit_test V hv e p).trans (ramified_model e action p).symm)

def ramifiedQ : (Points K A ⧸ ramifiedUnits V A) ≃+ b.Q disc :=
  (QuotientAddGroup.quotientAddEquivOfEq (ramified_integral V hv e action)).trans
    (ramified e action).quotient

theorem ramifiedQ_mk (p : Points K A) :
    ramifiedQ V hv e action (QuotientAddGroup.mk' (ramifiedUnits V A) p) =
      b.reduce disc ((ramified e action).identify p) := rfl

end

section
variable {A : Type} [CommRing A] [HopfAlgebra L A] [IsCocomm L A]
  (e : AddMonoidAlgebra L (characters T) ≃ₐc[L] A)

def units (V : ValuationSubring Ω) (A : Type) [CommRing A] [HopfAlgebra L A] :
    AddSubgroup (Points L A) :=
  directUnits V L A

omit [IsCocomm L A] in
include hv in
theorem ordinary_integral (p : Points L A) :
    p ∈ units V A ↔ ordinary e p ∈ (Unramified.orders disc T).ker := by
  rw [AddMonoidHom.mem_ker, funext_iff]
  exact geometric_unit_iff V hv e (points L A p)

omit [IsCocomm L A] in
include hv in
theorem ordinary_image :
    (units V A).map (ordinary e).toAddMonoidHom = (Unramified.orders disc T).ker := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact (ordinary_integral V hv e p).mp hp
  · intro a ha
    obtain ⟨p, rfl⟩ := (ordinary e).surjective a
    exact ⟨p, (ordinary_integral V hv e p).mpr ha, rfl⟩

def ordinaryQ : (Points L A ⧸ units V A) ≃+ Unramified.Q disc T :=
  QuotientAddGroup.congr _ _ (ordinary e) (ordinary_image V hv e)

theorem ordinaryQ_mk (p : Points L A) :
    ordinaryQ V hv e (QuotientAddGroup.mk' (units V A) p) =
      QuotientAddGroup.mk' (Unramified.orders disc T).ker (ordinary e p) := rfl

end
end Liu1912.Target
