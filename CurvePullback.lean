module

public import CompletedOrder
public import FixedParameter

/-! Extension of the closed point ideal through the actual completion map.
Only the factor of pB at c survives in the completion at c. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries CompletedFibre
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B]

def chartMap (p : Ideal A) (d : AdicCompletion p A ≃+* O) : A →+* O :=
  d.toRingHom.comp (algebraMap A _)

theorem ideal_chart [IsNoetherianRing A] (p : Ideal A) [p.IsMaximal]
    (d : AdicCompletion p A ≃+* O) :
    p.map (chartMap p d) = Ideal.span {X} := by
  let _ := Ideal.Quotient.field p
  have hm := RingHom.ker_isMaximal_of_surjective (AdicCompletion.evalOneₐ p).toRingHom
    (AdicCompletion.evalOneₐ_surjective p)
  rw [AdicCompletion.ker_evalOneₐ_eq_map p (IsNoetherian.noetherian p)] at hm
  rw [chartMap, ← Ideal.map_map, ← (irreducible_X (R := ℂ)).maximalIdeal_eq]
  exact IsLocalRing.eq_maximalIdeal (hm.map_bijective d.toRingHom d.bijective)

theorem off_chart (p q : Ideal A) [p.IsMaximal] [q.IsMaximal]
    (ne : q ≠ p) (d : AdicCompletion p A ≃+* O) : q.map (chartMap p d) = ⊤ := by
  obtain ⟨x, hx, hxp⟩ := Set.not_subset.mp (show ¬ (q : Set A) ⊆ p from
    fun le => ne (Ideal.IsMaximal.eq_of_le ‹q.IsMaximal› ‹p.IsMaximal›.ne_top le))
  apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
  have hv := (CompletedOrder.affine_centre p d x).not.mpr hxp
  exact not_not.mp ((CompletedOrder.vanish_disc (chartMap p d x)).not.mp hv)

variable [IsDomain A] [IsNoetherianRing A] [IsDedekindDomain B]
  [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (c : p.primesOver B)

theorem baseMap_apply (a : A) :
    baseMap p B hp c (algebraMap A _ a) =
      algebraMap B (AdicCompletion c.val B) (algebraMap A B a) := by
  change completed p B hp ((algebraMap A (AdicCompletion p A) a) ⊗ₜ[A] (1 : B)) c = _
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul, completed_one_tmul]

omit [IsNoetherianRing A] in
include hp in
theorem chart_factor (e : AdicCompletion c.val B ≃+* O) :
    (p.map (algebraMap A B)).map (chartMap c.val e) =
      (Ideal.span {X} : Ideal O) ^ c.val.ramificationIdx A := by
  classical
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  rw [factorization p B hp]
  change (Ideal.mapHom (chartMap c.val e)) _ = _
  rw [map_prod, Fintype.prod_eq_single c]
  · change (c.val ^ c.val.ramificationIdx A).map (chartMap c.val e) = _
    rw [Ideal.map_pow, ideal_chart]
  · intro y hy
    have : y.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
    change (y.val ^ y.val.ramificationIdx A).map (chartMap c.val e) = _
    rw [Ideal.map_pow, off_chart _ _ (Subtype.coe_ne_coe.mpr hy), ← Ideal.one_eq_top, one_pow]

def onCharts (d : AdicCompletion p A ≃+* O) (e : AdicCompletion c.val B ≃+* O) : O →+* O :=
  e.toRingHom.comp ((baseMap p B hp c).comp d.symm.toRingHom)

theorem onCharts_apply (d : AdicCompletion p A ≃+* O) (e : AdicCompletion c.val B ≃+* O)
    (a : A) : onCharts p hp c d e (chartMap p d a) = chartMap c.val e (algebraMap A B a) := by
  change e (baseMap p B hp c (d.symm (d (algebraMap A _ a)))) = _
  rw [RingEquiv.symm_apply_apply, baseMap_apply]
  rfl

theorem onCharts_span (d : AdicCompletion p A ≃+* O) (e : AdicCompletion c.val B ≃+* O) :
    Ideal.span {onCharts p hp c d e X} = (Ideal.span {X} : Ideal O) ^ c.val.ramificationIdx A := by
  have he : (onCharts p hp c d e).comp (chartMap p d) =
      (chartMap c.val e).comp (algebraMap A B) :=
    RingHom.ext (onCharts_apply p hp c d e)
  have h := chart_factor p hp c e
  rwa [Ideal.map_map, ← he, ← Ideal.map_map, ideal_chart, Ideal.map_span, Set.image_singleton] at h

variable [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]

def ComplexChart {R : Type} [CommRing R] [Algebra ℂ R] (q : Ideal R)
    (d : AdicCompletion q R ≃+* O) : Prop :=
  ∀ z : ℂ, d (algebraMap R _ (algebraMap ℂ R z)) = C z

theorem onCharts_C (d : AdicCompletion p A ≃+* O) (e : AdicCompletion c.val B ≃+* O)
    (hd : ComplexChart p d) (he : ComplexChart c.val e) (z : ℂ) :
    onCharts p hp c d e (C z) = C z := by
  have h := onCharts_apply p hp c d e (algebraMap ℂ A z)
  rw [← IsScalarTower.algebraMap_apply] at h
  exact (congrArg (onCharts p hp c d e) (hd z).symm).trans (h.trans (he z))

omit [Algebra ℂ A] [IsScalarTower ℂ A B] in
theorem adjust_upstairs (d : AdicCompletion p A ≃+* O) (e : AdicCompletion c.val B ≃+* O)
    (he : ComplexChart c.val e) :
    ∃ dc : AdicCompletion c.val B ≃+* O, ComplexChart c.val dc ∧
      onCharts p hp c d dc X = X ^ c.val.ramificationIdx A := by
  obtain ⟨r, hr, hc⟩ := coordinate_of_span (exponent p B hp c) _ (onCharts_span p hp c d e)
  refine ⟨e.trans r.symm, fun z => ?_, ?_⟩
  · rw [RingEquiv.trans_apply, he z, RingEquiv.symm_apply_eq]
    exact (hc z).symm
  · change r.symm (onCharts p hp c d e X) = _
    exact r.symm_apply_eq.mpr hr.symm

/-- For any fixed complex base coordinate realize the desired power map on
every series, not merely on a generator of the maximal ideal. -/
theorem realize_power (d : AdicCompletion p A ≃+* O) (hd : ComplexChart p d)
    (e : AdicCompletion c.val B ≃+* O) (he : ComplexChart c.val e)
    (φ : O →+* O) (hC : ∀ z, φ (C z) = C z) (hX : φ X = X ^ c.val.ramificationIdx A) :
    ∃ dc : AdicCompletion c.val B ≃+* O, ComplexChart c.val dc ∧
      dc.toRingHom.comp (baseMap p B hp c) = φ.comp d.toRingHom := by
  obtain ⟨dc, hdc, hx⟩ := adjust_upstairs p hp c d e he
  have H : onCharts p hp c d dc = φ := by
    refine disc_hom_ext (fun z => (onCharts_C p hp c d dc hd hdc z).trans (hC z).symm)
      (hx.trans hX.symm) ?_
    rw [hX, map_pow, constantCoeff_X, zero_pow (exponent p B hp c).ne']
  refine ⟨dc, hdc, RingHom.ext fun f => ?_⟩
  have h := DFunLike.congr_fun H (d f)
  change dc (baseMap p B hp c (d.symm (d f))) = φ (d f) at h
  rwa [RingEquiv.symm_apply_apply] at h

end Liu1912.Curve
