module

public import CurveIntegralRead
public import CurveExact

/-! Identify the kernel with the image of the integral relation
lattice on the geometric support. The ramified result is conditional
on the target torus and the transfer. The ordinary target is a model. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory Limits CurveScheme CurveFibre CurveQuotient
open FreeAbelianGroup
open Quadratic CurveTransfer
open scoped Pointwise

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

set_option maxHeartbeats 1200000 in
theorem integral_conditional :
    letI := labelAction η c h
    ∀ {s : GroupOf η} {b : Branch T}
      (_ : Reflected ρ f hf (Fin n) y π d dc s) (_ : ∀ j, s • j = b.s j)
      {E : Type} [CommRing E] [Algebra K E]
      (F : Presentation ρ f hf (Fin n) y dc K E)
      [Finite (Points ell (f y))] (w : ∀ z : Points ell (f y), completedAt z.val ≃+* O)
      {C : Type} [CommRing C] [Algebra K C] (W : Weil C E)
      (S : Source b C)
      (_ : ∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (F.σ j)).val)
      {A D : Type} [CommRing A] [Algebra K A] [AddCommGroup D]
      {T₀ : AffineTorus b A D} (φ : Transfer T₀ S) (_ : Frame T b.s),
    ∃! ψ : Words (Points ell (f y)) →+ (D ⧸ T₀.integral),
      (∀ q, ψ (CurveFibre.valuation F.e w (W.points q)) =
        QuotientAddGroup.mk' T₀.integral (φ.onPoints q)) ∧
      Function.Surjective ψ ∧ ψ.ker = (value P).ker.map (integralDivisor η c h ρ f hf y rfl) := by
  let _ := labelAction η c h
  intro s b H hs E _ _ F _ w C _ _ W S hS A D _ _ _ T₀ φ fr
  rw [integral_rel_image]
  exact conditional_bridge H hs F w W S hS φ fr

set_option maxHeartbeats 1200000 in
theorem integral_split :
    letI := labelAction η c h
    ∀ (_ : Ordinary ρ f hf (Fin n) y π d dc)
      {E : Type} [CommRing E] [Algebra L E] (F : Presentation ρ f hf (Fin n) y dc L E)
      [Finite (Points ell (f y))] (w : ∀ z : Points ell (f y), completedAt z.val ≃+* O)
      {s : Fin n → Fin n} (_ : Frame T s),
    ∃! ψ : Words (Points ell (f y)) →+ Unramified.Q disc T,
      (∀ a, ψ (CurveFibre.valuation F.e w a) = QuotientAddGroup.mk'
        (Unramified.orders disc T).ker (Unramified.product T (canonical_tuple F a))) ∧
      Function.Surjective ψ ∧ ψ.ker = (value P).ker.map (integralDivisor η c h ρ f hf y rfl) := by
  let _ := labelAction η c h
  intro H E _ _ F _ w s fr
  rw [integral_rel_image]
  exact ordinary_bridge T H F w fr

end Liu1912.Cartan.Based.Xmin
