module

public import CurveQuotientMove
public import CurveCover

/-! The formal neighbourhood of the entire scheme-theoretic fibre.
First complete at the extended ideal, keeping its multiplicities, then
identify the result with the product indexed by actual points. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre
open Fibre.Affine Curve Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite I] [Nonempty I] [MulAction.IsPretransitive G I]
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [Smooth (f ≫ π)] (hdim : topologicalKrullDim X = 1)
  {U : X.Opens} (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U) (hx : IsClosed {f y})

include π hdim hx in
set_option maxHeartbeats 1400000 in
theorem formal_neighbourhood :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
    let l := toBase ρ f hf I
    let c := CurveScheme.fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    letI : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
    letI : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
    letI : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
      Ideal.IsMaximal.of_liesOver_isMaximal c.val p
    ∃ F : AdicCompletion (p.map (algebraMap Γ(X, U) D)) D ≃+* Functions l (f y),
      (∀ z : Points l (f y), ∃ a, Test l z a) ∧
      (∀ q : p.primesOver D, ∃ (z : Points l (f y)) (v : completedAt z.val ≃+* discAt q),
        z.val = chart ρ f hf I ⟨U, hU⟩ (CurveSpec.point q.val) ∧
        ∀ a : D, v (F (algebraMap D _ a) z) = algebraMap D _ a) ∧
      (∃ hD : Algebra.IsIntegral Γ(X, U) D,
        letI := hD
        let i := chart ρ f hf I ⟨U, hU⟩
        ∀ q : p.primesOver D, ∃ (z : Points l (f y)) (hz : i (CurveSpec.point q.val) = z.val)
          (h : p.map (algebraMap Γ(X, U) D) ≤ q.val),
          ∀ t, completedPull i hz (F t z) = CurveSpec.completedOver p q (CompletionCRT.project h t)) ∧
      ∀ j : I, ∃ h : p.map (algebraMap Γ(X, U) D) ≤ c.val.comap (projection G j).toRingHom,
        ∀ t, read ρ f hf y j (F t) =
          sectionToStalk (hU.preimage f) ⟨y, hy⟩ (FormalMap.pull (projection G j).toRingHom h t) := by
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := dedekind_sections hU hdim.le (smooth_normal π hdim.le)
  have := dedekind_above f hU hdim.le (smooth_normal_above π f hdim.le)
  have : Algebra.FiniteType ℂ Γ(X, U) := finiteType_sections π hU
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  let x : U := ⟨f y, hy⟩
  let p := (hU.primeIdealOf x).asIdeal
  let c := CurveScheme.fibreEquiv f hU x ⟨y, rfl⟩
  obtain ⟨hm, hp⟩ := closed_prime hU x hx (by rw [hdim]; exact zero_lt_one)
  have : p.IsMaximal := hm
  have : ((hU.preimage f).primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  have : IsDedekindDomain D := quotient_dedekind G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  have : Module.Finite Γ(X, U) D := quotient_finite G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  have : Algebra.FiniteType ℂ D := quotient_finiteType G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  have : Module.IsTorsionFree Γ(X, U) D := quotient_torsionFree G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) I
  let l := toBase ρ f hf I
  let i : CurveSpec.space D ⟶ quotient ρ f hf I := chart ρ f hf I ⟨U, hU⟩
  have : IsOpenImmersion i := chart_open ρ f hf I ⟨U, hU⟩
  have hi : i ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec := chart_toBase ρ f hf I ⟨U, hU⟩
  have hc : l ⁻¹ᵁ U = i.opensRange := toBase_preimage ρ f hf I ⟨U, hU⟩
  let R := onChart l hU x i hi hc
  let F := (CompletedFibre.decompose p D hp).trans R.symm
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨q, rfl⟩ := (points_bijective l hU x i hi hc).2 z
    obtain ⟨d, _⟩ := exists_chart_above p hp q
    let e := (discEquiv l hU x i hi q).trans d
    obtain ⟨a, ha, _⟩ := CurveFibre.prescribe l (toPoint l hU x i hi q) (e.symm PowerSeries.X)
      (PowerSeries.irreducible_X.map e.symm)
    exact ⟨a, ha⟩
  · intro q
    refine ⟨toPoint l hU x i hi q, discEquiv l hU x i hi q, rfl, fun a => ?_⟩
    change R (F (algebraMap D _ a)) q = _
    rw [show R (F (algebraMap D _ a)) = CompletedFibre.decompose p D hp (algebraMap D _ a)
      from R.apply_symm_apply _]
    exact CompletedFibre.decompose_apply p D hp a q
  · refine ⟨inferInstance, fun q => ?_⟩
    have le : p.map (algebraMap Γ(X, U) D) ≤ q.val :=
      Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q.val p).le
    refine ⟨toPoint l hU x i hi q, rfl, le, fun t => ?_⟩
    rw [← onChart_pull l hU x i hi hc (F t) q]
    change CurveSpec.completedOver p q (R (F t) q) = _
    rw [show R (F t) = CompletedFibre.decompose p D hp t from R.apply_symm_apply _]
    rfl
  · intro j
    let q := image G p (c, j)
    let b := sectionToStalk (hU.preimage f) ⟨y, hy⟩
    have le : p.map (algebraMap Γ(X, U) D) ≤ c.val.comap (projection G j).toRingHom :=
      Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q.val p).le
    refine ⟨le, ?_⟩
    let B := b.symm.toRingHom.comp ((read ρ f hf y j).comp F.toRingHom)
    suffices B = FormalMap.pull (projection G j).toRingHom le by
      intro t
      exact b.symm_apply_eq.mp (DFunLike.congr_fun this t)
    apply FormalMap.unique
    intro a
    change b.symm (read ρ f hf y j (F (algebraMap D _ a))) = _
    apply b.symm_apply_eq.mpr
    have hz : label ρ f hf j y = (toPoint l hU x i hi q).val := label_local ρ f hf ⟨U, hU⟩ ⟨y, hy⟩ j
    rw [read_at ρ f hf y j _ hz,
      ← pull_onChart l hU x i hi hc _ q (label ρ f hf j) (localLabel ρ f hf U j)
        (ι_label ρ f hf ⟨U, hU⟩ j) ⟨y, hy⟩ rfl hz]
    have h : R (F (algebraMap D _ a)) q = algebraMap D (discAt q) a := by
      simp only [F, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
      exact CompletedFibre.decompose_apply p D hp a q
    change onChart l hU x i hi hc (F (algebraMap D _ a)) q = _ at h
    rw [h]
    have e := DFunLike.congr_fun (CurveSpec.chart_square G p (hU.preimage f) ⟨y, hy⟩
      (comap_point f hU (hU.preimage f) y hy) j) (algebraMap D (discAt q) a)
    refine e.trans ?_
    exact congrArg b (FormalMap.pull_affine (projection G j).toRingHom
      (p := q.val) (q := c.val) le_rfl a)

end Liu1912.CurveQuotient
