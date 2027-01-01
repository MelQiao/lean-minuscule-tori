module

public import CurveAtlasSource
public import CurveWeilAt
public import CurveExamples
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Unramified.Field

/-! Diagnostic examples for the normalization of a root, scheme fibres
and the distinction between projections and their orders. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveControls

section
open Quadratic PowerSeries

theorem two_nonzero : (2 : O) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℂ)) h
  rw [← one_add_one_eq_two, map_add, map_one, map_zero] at this
  norm_num at this

theorem not_same_unit (b : O) (hb : IsUnit b) :
    X * discBaseChange b ≠ -(X : O) * discBaseChange b := by
  have hne : X * discBaseChange b ≠ 0 :=
    mul_ne_zero X_ne_zero (hb.map discBaseChange).ne_zero
  rw [neg_mul]
  intro h
  apply mul_ne_zero two_nonzero hne
  linear_combination h

theorem odd_higher_order_no_unit :
    ¬ ∃ b : O, IsUnit b ∧ (X : O)^3 = X * discBaseChange b := by
  rintro ⟨b, hb, h⟩
  have e : X ^ 2 = discBaseChange b := mul_left_cancel₀ X_ne_zero (by
    rw [← h]
    ring)
  have : IsUnit ((X : O)^2) := e.symm ▸ hb.map discBaseChange
  exact irreducible_X.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self X (by decide : 2 ≠ 0)) this)

theorem non_odd_impossible :
    ¬ ∃ b : O, X + X ^ 2 = X * discBaseChange b := by
  rintro ⟨b,h⟩
  have e := congrArg discTwist h
  have fixed := (disc_fixed_iff (discBaseChange b)).mpr ⟨b,rfl⟩
  rw [map_add, map_pow, map_mul, discTwist_X, fixed, neg_mul, ← h] at e
  have e' : ((2 : O) * X^2) = 0 := by linear_combination e
  exact mul_ne_zero two_nonzero (pow_ne_zero 2 X_ne_zero) e'

theorem unnormalized_root :
    let z := (X : O)
    let r := z * discBaseChange (1 + X)
    Irreducible r ∧ discTwist r = -r ∧ r ≠ z ∧ r ≠ -z := by
  dsimp only
  have h : IsUnit ((1 : O) + X) := by rw [isUnit_iff_constantCoeff]; simp
  have e := (disc_fixed_iff _).mpr (show ∃ b : O, discBaseChange b = discBaseChange (1 + X)
    from ⟨_, rfl⟩)
  refine ⟨(show Associated X (X * discBaseChange (1 + X)) from
    ⟨(h.map discBaseChange).unit, rfl⟩).irreducible irreducible_X, ?_, ?_, ?_⟩
  · rw [map_mul, discTwist_X, e, neg_mul]
  · intro he
    have q : discBaseChange (1 + X) = discBaseChange 1 :=
      mul_left_cancel₀ X_ne_zero (by rw [he, map_one, mul_one])
    exact X_ne_zero (add_eq_left.mp (discBaseChange_injective q))
  · intro he
    have q : discBaseChange (1 + X) = discBaseChange (-1) :=
      mul_left_cancel₀ X_ne_zero (by rw [he, map_neg, map_one, mul_neg_one])
    have r := congrArg (constantCoeff (R := ℂ)) (discBaseChange_injective q)
    norm_num at r

end

section
open DualNumber TrivSqZeroExt

theorem invisible_thickening :
    (∃! _χ : ℂ[ε] →ₐ[ℂ] ℂ, True) ∧ ¬ Algebra.Etale ℂ ℂ[ε] := by
  constructor
  · refine ⟨fstHom ℂ ℂ ℂ, trivial, fun χ _ => ?_⟩
    apply DualNumber.algHom_ext
    have hs : χ ε ^ 2 = 0 := by rw [← map_pow, eps_pow_two, map_zero]
    exact eq_zero_of_pow_eq_zero hs
  · intro h
    have := Algebra.FormallyUnramified.isReduced_of_field ℂ ℂ[ε]
    have nil : IsNilpotent (ε : ℂ[ε]) := ⟨2, eps_pow_two⟩
    have he : (ε : ℂ[ε]) = 0 := nil.eq_zero
    exact one_ne_zero (congrArg (fun x : ℂ[ε] => x.snd) he)

end

section
open Liu1912 AlgebraicGeometry CategoryTheory Liu1912.CurveScheme Liu1912.CurveFibre
  Liu1912.Quadratic Liu1912.CurveQuotient
open scoped Pointwise
variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {E : Type} [CommRing E] [Algebra K E]
  {n : ℕ} [MulAction G (Fin n)]
  {s : G}
  (H : Reflected ρ f hf (Fin n) y π d dc s)
  (M : Presentation ρ f hf (Fin n) y dc K E)
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  {R : Type} [CommRing R] [Algebra K R] (W : Weil R E)

include H in
theorem unequal_swapped (j : Fin n) (hj : s • j ≠ j) :
    (W.coordinate (M.σ (s • j))).val ≠ (W.coordinate (M.σ j)).val ∧
    ∀ p : R →ₐ[K] K, (M.σ (s • j) (W.points p).val).order = (M.σ j (W.points p).val).order := by
  choose v _ using H.discs
  constructor
  · let d' := v (atLabel ρ f hf y j)
    obtain ⟨a, ha, _, _, hne, _, _⟩ := CurveExamples.distinct_readings H j hj
      (d'.symm PowerSeries.X) (PowerSeries.irreducible_X.map d'.symm)
    obtain ⟨x, _, _, hr⟩ := M.realize v ha
    obtain ⟨p, rfl⟩ := W.points.surjective x
    intro he
    have he' := congrArg (Quadratic.extend p) he
    rw [W.evaluation, W.evaluation, hr, hr] at he'
    exact hne (dc.injective (HahnSeries.ofPowerSeries_injective he'))
  · intro p
    rw [M.reflected_order v H, M.reflected_order v H,
      (H.same (s • j) j).mpr (.inr rfl), ite_eq_right hj, ite_eq_right ((MulAction.injective s).ne hj)]

end

end Liu1912.CurveControls
