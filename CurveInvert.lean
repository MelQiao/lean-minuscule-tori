module

public import CurvePuncture

/-! A parameter on the base is enough to puncture the entire formal fibre.
Both labels of a two-element orbit see the same point of the quotient. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme Quadratic

def basePull {X Z : Scheme.{0}} (l : Z ⟶ X) (x : X) : completedAt x →+* Functions l x :=
  RingHom.pi fun w => completedPull l w.property

theorem change_order {X : Scheme.{0}} {x : X} (d e : completedAt x ≃+* O) (a : completedAt x) :
    (d a : L).order = (e a : L).order := by
  have h := order_discLift (e.symm.trans d) (e a : L)
  rw [discLift_coe, RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at h
  exact h

end Liu1912.CurveFibre

namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  (v : ∀ z : Points (toBase ρ f hf I) (f y), completedAt z.val ≃+* O)
  {t : completedAt (f y)} (ht : Irreducible t)

local notation "l" => (toBase ρ f hf I)

theorem TwoMaps.lower_order {j : I} {lo hi : O →+* O}
    (H : TwoMaps ρ f hf y j π d dc lo hi) (a : completedAt (f y)) :
    let z := atLabel ρ f hf y j
    (v z (basePull l (f y) a z) : L).order = (lo (d a) : L).order := by
  obtain ⟨e, _, h, _⟩ := H
  exact (change_order _ e (completedPull l (label_over ρ f hf y j) a)).trans
    (congrArg (fun z : O => (z : L).order) (h _))

variable {s : G}

include ht in
theorem Reflected.base_order [DecidableEq I] (H : Reflected ρ f hf I y π d dc s) (j : I) :
    let z := atLabel ρ f hf y j
    (v z (basePull l (f y) t z) : L).order = if s • j = j then 1 else 2 := by
  by_cases h : s • j = j
  · rw [ite_eq_left h]
    exact ((H.fixed j h).lower_order v t).trans (order_coe_parameter (ht.map d))
  · rw [ite_eq_right h]
    exact ((H.moved j h).lower_order v t).trans (parameter_orders (ht.map d)).2.2

include ht in
theorem Ordinary.base_order (H : Ordinary ρ f hf I y π d dc) (j : I) :
    let z := atLabel ρ f hf y j
    (v z (basePull l (f y) t z) : L).order = 1 :=
  ((H.maps j).lower_order v t).trans (order_coe_parameter (ht.map d))

variable [Finite (Points (toBase ρ f hf I) (f y))]

include ht in
theorem Reflected.invert (H : Reflected ρ f hf I y π d dc s) :
    letI := (regular l (f y)).toAlgebra
    IsLocalization.Away (basePull l (f y) t) (Meromorphic l (f y)) := by
  classical
  choose u _ using H.discs
  apply puncture u
  intro z
  obtain ⟨j, rfl⟩ := H.onto z
  exact lt_of_lt_of_eq (by split <;> decide) (H.base_order u ht j).symm

include ht in
theorem Ordinary.invert (H : Ordinary ρ f hf I y π d dc) :
    letI := (regular l (f y)).toAlgebra
    IsLocalization.Away (basePull l (f y) t) (Meromorphic l (f y)) := by
  choose u _ using H.discs
  apply puncture u
  intro z
  obtain ⟨j, rfl⟩ := H.bijective.2 z
  exact lt_of_lt_of_eq zero_lt_one (H.base_order u ht j).symm

end Liu1912.CurveQuotient
