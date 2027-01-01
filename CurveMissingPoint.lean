module

public import CurveRead

/-! If even one point is left out by the labels, changing only its
coordinate can leave all the projections unchanged. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {y : Y}
  {dc : completedAt y ≃+* O}
  {F E : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]
  (P : Presentation ρ f hf I y dc F E)
local notation "l" => (toBase ρ f hf I)
variable (v : ∀ z : Points (toBase ρ f hf I) (f y), completedAt z.val ≃+* O)
  (w : Points (toBase ρ f hf I) (f y)) (hw : ∀ j, atLabel ρ f hf y j ≠ w)

include hw v in
theorem Presentation.unobserved :
    ∃ Q : Presentation ρ f hf I y dc F E, Q.σ = P.σ ∧ Q ≠ P := by
  classical
  let t (z : Points l (f y)) : completedAt z.val ≃+* completedAt z.val :=
    if z = w then ((v z).trans discTwist).trans (v z).symm else RingEquiv.refl _
  let m : Meromorphic l (f y) ≃+* Meromorphic l (f y) :=
    RingEquiv.piCongrRight fun z => IsFractionRing.ringEquivOfRingEquiv (t z)
  have reg (a : Functions l (f y)) :
      m (regular l (f y) a) = regular l (f y) (fun z => t z (a z)) :=
    funext fun z => IsFractionRing.ringEquivOfRingEquiv_algebraMap (t z) (a z)
  have hh (j : I) (a : Functions l (f y)) :
      P.σ j ((P.e.trans m.symm).symm (regular l (f y) a)) = (dc (read ρ f hf y j a) : L) := by
    change P.σ j (P.e.symm (m (regular l (f y) a))) = _
    rw [reg, P.pull, read_eq, read_eq]
    simp only [t, ite_eq_right (hw j), RingEquiv.refl_apply]
  let Q : Presentation ρ f hf I y dc F E := ⟨P.e.trans m.symm, P.σ, hh⟩
  refine ⟨Q, rfl, fun h => ?_⟩
  let a (z : Points l (f y)) := (v z).symm PowerSeries.X
  let b := regular l (f y) a
  have hm : m b = b := by
    have h' : Q.e.symm b = P.e.symm b := by rw [h]
    exact P.e.symm.injective h'
  have he := congrArg (series w (v w)) hm
  dsimp only [b] at he
  rw [reg, series_regular, series_regular] at he
  have hh' := HahnSeries.ofPowerSeries_injective he
  simp only [t, a, ite_eq_left rfl, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
    discTwist_X] at hh'
  have bad := congrArg (PowerSeries.coeff (R := ℂ) 1) hh'
  norm_num at bad

end Liu1912.CurveQuotient
