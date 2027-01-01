module

public import CurveIntegralRead
public import CurveWeilOrdinary

/-! A single representative for each geometric divisor, with the
specified orders at all integral minuscule labels simultaneously. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory Limits CurveScheme CurveFibre CurveQuotient
open FreeAbelianGroup
open Quadratic

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
    {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r m}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)
    {X Y : Scheme.{0}} (ρ : GroupOf η →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    [Finite (GroupOf η)] [IsAffineHom f]
    (y : Y) (π : X ⟶ Spec (.of ℂ)) (d : completedAt (f y) ≃+* O)
    (dc : completedAt y ≃+* O)

local notation "ell" => (toBase ρ f hf (Fin n))
local notation "pt" => (point η c h ρ f hf y rfl)
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct Pointwise
variable {F A E : Type} [CommRing F] [CommRing A] [CommRing E] [Algebra F A] [Algebra F E]

theorem realize_ramified [Algebra F K] (s : GroupOf η) :
    letI := labelAction η c h
    letI := natural η
    ∀ (_H : Reflected ρ f hf (Fin n) y π d dc s)
      (M₀ : Presentation ρ f hf (Fin n) y dc K (K ⊗[F] E))
      [Finite (Points ell (f y))]
      (W : CurveWeilBase.Model F A E),
      ∃ (v : ∀ z : Points ell (f y), completedAt z.val ≃+* O),
        ∀ D : Words (Points ell (f y)), ∃ q : A →ₐ[F] K,
        let b := W.ramified.points (AlgHom.liftEquiv F K A K q)
        valuation M₀.e v b = D ∧
        ∀ a : Integral P,
          let i := (integralLabels c h).symm a
          let n₀ := toFinsupp D (pt a)
          (s • a = a → (M₀.σ i b.val).order = 2 * n₀) ∧
          (s • a ≠ a → (M₀.σ i b.val).order = n₀ ∧ (M₀.σ (s • i) b.val).order = n₀) ∧
          M₀.σ (s • i) b.val = twist (M₀.σ i b.val) := by
  let _ := labelAction η c h
  let _ := natural η
  intro H M₀ _ W
  choose v hv using H.discs
  refine ⟨v, fun D => ?_⟩
  obtain ⟨q, hq⟩ := ((valuation_onto M₀.e v).comp
    (W.ramified.points.surjective.comp (AlgHom.liftEquiv F K A K).surjective)) D
  let b := W.ramified.points (AlgHom.liftEquiv F K A K q)
  change valuation M₀.e v b = D at hq
  refine ⟨q, hq, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
  have act : s • integralLabels c h i = integralLabels c h (s • i) :=
    (integral_label_equivariant c h η s i).symm
  simp only [act, ne_eq, Equiv.apply_eq_iff_eq, point_label, Equiv.symm_apply_apply]
  have ho := M₀.reflected_order v H b i
  rw [hq] at ho
  refine ⟨fun hi => ?_, fun hi => ?_, M₀.conjugate H _ _⟩
  · rw [ite_eq_left hi] at ho
    exact ho
  · rw [ite_eq_right hi, one_mul] at ho
    exact ⟨ho, by rw [M₀.conjugate H, order_twist (b.isUnit.map (M₀.σ i)).ne_zero]; exact ho⟩

theorem realize_ordinary [Algebra F L] :
    letI := labelAction η c h
    ∀ (_H : Ordinary ρ f hf (Fin n) y π d dc)
      (M₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F] E))
      [Finite (Points ell (f y))]
      (W : CurveWeilBase.Model F A E),
      ∃ (v : ∀ z : Points ell (f y), completedAt z.val ≃+* O),
        ∀ D : Words (Points ell (f y)), ∃ q : A →ₐ[F] L,
        let b := Units.mapEquiv (Algebra.TensorProduct.comm F E L).toMulEquiv
          (CurveWeilBase.push F q W.universal)
        valuation M₀.e v b = D ∧
        ∀ a : Integral P, (M₀.σ ((integralLabels c h).symm a) b.val).order =
          toFinsupp D (pt a) := by
  let _ := labelAction η c h
  intro H M₀ _ W
  choose v hv using H.discs
  refine ⟨v, fun D => ?_⟩
  obtain ⟨q, hq⟩ := ((valuation_onto M₀.e v).comp
    ((Units.mapEquiv (Algebra.TensorProduct.comm F E L).toMulEquiv).surjective.comp
      (W.represents L).surjective)) D
  let b := Units.mapEquiv (Algebra.TensorProduct.comm F E L).toMulEquiv
    (CurveWeilBase.push F q W.universal)
  change valuation M₀.e v b = D at hq
  refine ⟨q, hq, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
  rw [Equiv.symm_apply_apply, point_label, ← hq]
  exact M₀.ordinary_order v H b i

end Liu1912.Cartan.Based.Xmin
