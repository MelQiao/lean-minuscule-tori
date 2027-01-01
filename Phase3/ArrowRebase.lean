module

public import ArrowNaturality
public import ArrowWeights
public import CurveWeilMove

/-! Identify the two copies of the divisor group over the same base
point. Re-expansion preserves normalized orders. The relation image
is invariant by (19.11), including at a branch. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic CurveQuotient
open FreeAbelianGroup Cartan.Based Cartan.Based.Xmin
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

section

variable {X Z : Scheme.{0}} (l : Z ⟶ X) {x y z : X}

def moveDiv (e : y = z) : Words (CurveFibre.Points l y) ≃+ Words (CurveFibre.Points l z) := by
  subst z
  exact AddEquiv.refl _

theorem same_orders (hy : y = x) (hz : z = x)
    [Finite (CurveFibre.Points l y)] [Finite (CurveFibre.Points l z)]
    {E E' : Type} [CommRing E] [CommRing E']
    (P : E ≃+* Meromorphic l y) (Q : E' ≃+* Meromorphic l z)
    (w : ∀ i : CurveFibre.Points l y, completedAt i.val ≃+* O)
    (w' : ∀ i : CurveFibre.Points l z, completedAt i.val ≃+* O)
    (a : Eˣ) (b : E'ˣ)
    (hg : rebase l hy (P a.val) = rebase l hz (Q b.val)) :
    moveDiv l (hy.trans hz.symm) (valuation P w a) = valuation Q w' b := by
  subst y
  subst z
  have he : unitEquiv P a = unitEquiv Q b := Units.ext hg
  change valuation P w a = _
  rw [valuation_independent P w w', valuation, he]
  rfl

end

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X) [IsAffineHom f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {y z : Y} (e : f y = f z) (g : GroupOf η) (hg : (ρ g).asIso.hom y = z)

local notation "l" => (toBase ρ f hf (Fin n))

theorem move_label (m : Words (Integral P)) :
    letI := labelAction η c h
    moveDiv l e (integralDivisor η c h ρ f hf y rfl m) =
      integralDivisor η c h ρ f hf y e m := by
  let _ := labelAction η c h
  generalize f z = x at e ⊢
  subst x
  rfl

include hg in
theorem move_word (m : Words (Integral P)) :
    letI := labelAction η c h
    moveDiv l e (integralDivisor η c h ρ f hf y rfl m) =
      integralDivisor η c h ρ f hf z rfl (translate η g m) := by
  let _ := labelAction η c h
  rw [move_label]
  subst z
  exact (integral_move η c h ρ f hf y e g rfl m).symm

omit [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced] [Finite (GroupOf η)] in
theorem translate_back (m : Words (Integral P)) :
    translate η g (translate η g⁻¹ m) = m := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of a => simp [translate]
  | neg m ih => rw [map_neg, map_neg, ih]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

include hg in
theorem move_rel :
    letI := labelAction η c h
    ∀ d, d ∈ (value P).ker.map (integralDivisor η c h ρ f hf y rfl) ↔
      moveDiv l e d ∈ (value P).ker.map (integralDivisor η c h ρ f hf z rfl) := by
  let _ := labelAction η c h
  have stable (a : GroupOf η) (m) (hm : m ∈ (value P).ker) :
      translate η a m ∈ (value P).ker := by
    rw [AddMonoidHom.mem_ker, translate_value, AddMonoidHom.mem_ker.mp hm]
    rfl
  intro d
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, stable g m hm, (move_word η c h ρ f hf e g hg m).symm⟩
  · rintro ⟨m, hm, he⟩
    refine ⟨_, stable g⁻¹ m hm, (moveDiv l e).injective ?_⟩
    rw [move_word η c h ρ f hf e g hg, translate_back, he]

end Liu1912.Arrow
