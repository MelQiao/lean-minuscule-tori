module

public import ArrowExchange
public import ArrowBranchAt

/-! Move the swap test to the generic presentation of the actual
geometric fibre. Every divisor and quotient test agrees. The two
images in the centralizer before quotienting are different. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Curve Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)
variable [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)

variable (spanP : Function.Surjective (value P)) (π : X ⟶ Spec (.of ℂ))
  [LocallyOfFiniteType π] (y : Y) (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)

local notation "δ" => (integralDivisor η c h ρ f hf y rfl)
variable (s : GroupOf η) (b : Branch T) (hb : letI := labelAction η c h; ∀ j, s • j = b.s j)

local notation "χ₀" => (rootCharacters c h spanP)
include hb in
theorem review_swap (simple : ∀ i, Frame T (T.s i))
    (H : BranchConclusion η c h he ρ f hf C J W μ spanP π y d dc s b hb) :
  letI := LocallyOfFiniteType.isLocallyNoetherian π
  letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  letI := toBase_finite ρ f hf (Fin n)
  letI := CurveFibre.finite_support l₀ (x := f y)
  letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
  ∃ (D : Presentation ρ f hf (Fin n) y dc K (K ⊗[F₀] E₀)),
    Generic f ρ hf y K dc D ∧
    ∃ p q : S →ₐ[F₀] K, image μ C p ≠ image μ C q ∧
      (∀ w : (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O),
        CurveFibre.valuation D.e w (weilUnit W p) = CurveFibre.valuation D.e w (weilUnit W q)) ∧
      (∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω]
        [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
        (Bv : ValuationSubring Ω), Dominates Bv →
        C.classOf K Bv (image μ C p) = C.classOf K Bv (image μ C q)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := Algebra.compHom L (algebraMap F₀ K)
  have : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  obtain ⟨v, _, O₀, D, hg, _, ⟨w₀⟩, _, act, ⟨R₀, hR, Z, hZ, _⟩, result⟩ := H
  obtain ⟨frame⟩ := Frame.all b simple
  obtain ⟨p', q', j, _, _, _, hOrd, _, hDistinct⟩ := swap_test b Z frame
  obtain ⟨p, rfl⟩ := (AlgHom.liftEquiv F₀ K S K).surjective p'
  obtain ⟨q, rfl⟩ := (AlgHom.liftEquiv F₀ K S K).surjective q'
  have hdiv (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O) :
      CurveFibre.valuation D.e w (weilUnit W p) = CurveFibre.valuation D.e w (weilUnit W q) := by
    apply (equivOfEquiv (O₀.points b hb)).symm.injective
    rw [weilUnit_ramified, weilUnit_ramified]
    apply (equivFinsupp _).injective
    ext z
    induction z using Quotient.inductionOn with
    | _ i =>
      have eq := hOrd i
      rw [D.pullOrder O₀ hb w W.ramified R₀ hR, D.pullOrder O₀ hb w W.ramified R₀ hR] at eq
      simp only [Branch.pullOrder] at eq
      change toFinsupp _ (b.proj i) = toFinsupp _ (b.proj i)
      split at eq <;> omega
  refine ⟨D, hg, p, q, ?_, hdiv, ?_⟩
  · intro heq
    apply hDistinct
    rw [transfer_image J.split μ v χ₀ R₀ act C Z hZ,
        transfer_image J.split μ v χ₀ R₀ act C Z hZ, heq]
  · intro Ω _ _ _ _ Bv hB
    obtain ⟨⟨_, _, _, ⟨ψ, hψ, _⟩, _⟩, _⟩ := result Bv hB w₀
    exact same_class W μ C Bv D.e w₀ hψ p q (hdiv w₀)

end Liu1912.Cartan.Based.Xmin
