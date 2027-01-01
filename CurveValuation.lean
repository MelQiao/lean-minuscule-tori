module

public import CurveRead
public import CurveValues

/-! Divisors before pullback and orders after pullback. The former
live on the actual support. The latter count ramification exactly once. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic FreeAbelianGroup
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y} {π : X ⟶ Spec (.of ℂ)}
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {F E : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]

local notation "l" => (toBase ρ f hf I)

variable (P : Presentation ρ f hf I y dc F E)
  [hfin : Finite (Points (toBase ρ f hf I) (f y))]
  (v : ∀ z : Points (toBase ρ f hf I) (f y), completedAt z.val ≃+* O)

set_option maxHeartbeats 500000

theorem Presentation.realize {w : Points (toBase ρ f hf I) (f y)} {a : Functions l (f y)} (ha : Test l w a) :
    ∃ u : Eˣ, P.e u.val = regular l (f y) a ∧ CurveFibre.valuation P.e v u = FreeAbelianGroup.of w ∧
      ∀ j, P.σ j u.val = (dc (read ρ f hf y j a) : L) := by
  obtain ⟨q, he, ho⟩ := valuation_test P.e v ha
  refine ⟨q, he, ho, fun j => ?_⟩
  rw [← P.localRead_apply, he, P.localRead_regular]

theorem Presentation.order (j : I) {low up : O →+* O} (A : TwoMaps ρ f hf y j π d dc low up)
    (τ : L →+* L) (hτ : ∀ a : O, (up a : L) = τ (a : L))
    (m : ℤ) (hm : ∀ a : L, (τ a).order = m * a.order) (a : Eˣ) :
    (P.σ j a.val).order = m * toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j) := by
  obtain ⟨w, _, _, hw⟩ := P.local_map j A τ hτ
  rw [← P.localRead_apply, hw, RingHom.comp_apply, hm, valuation_coeff, series_order _ (v _) w]

theorem Presentation.ordinary_order (H : Ordinary ρ f hf I y π d dc) (a : Eˣ) (j : I) :
    (P.σ j a.val).order = toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j) := by
  rw [P.order v j (H.maps j) (RingHom.id _) (fun _ => rfl) 1 (fun _ => (one_mul _).symm),
    one_mul]

theorem Presentation.reflected_order [DecidableEq I] {s : G}
    (H : Reflected ρ f hf I y π d dc s) (a : Eˣ) (j : I) :
    (P.σ j a.val).order = (if s • j = j then 2 else 1) *
      toFinsupp (CurveFibre.valuation P.e v a) (atLabel ρ f hf y j) := by
  by_cases hj : s • j = j
  · rw [ite_eq_left hj]
    exact P.order v j (H.fixed j hj) baseChange coe_discBaseChange 2 order_baseChange a
  · rw [ite_eq_right hj]
    exact P.order v j (H.moved j hj) (RingHom.id _) (fun _ => rfl) 1 (fun _ => (one_mul _).symm) a

end Liu1912.CurveQuotient
