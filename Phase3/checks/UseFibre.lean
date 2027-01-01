module

public import PhaseThree
public import Correction

/-! Liu v3, pp. 384–385. Read the paper's single-point test functions
on the same Weil representatives used to define the map on divisors.
In the branched case recompute the kernel from the trace criterion
and the explicit correcting pair, without using Compared's kernel field. -/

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

open CurveFibre

theorem ordinary_parameter (out : OrdinaryConclusion η c h he ρ f hf C J W μ spanP π y d dc) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := labelAction η c h
    letI := transitive η c h he
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := (genericPull l₀).toAlgebra
    letI := toBase_finite ρ f hf (Fin n)
    letI := CurveFibre.finite_support l₀ (x := f y)
    letI := (expansion d).toAlgebra
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω]
      (Bv : ValuationSubring Ω), Dominates Bv →
      ∀ (p : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀)), Generic f ρ hf y L dc p →
      ∀ (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O),
      ∃ ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q L Bv,
        Induced W μ C Bv p.e w ψ ∧ Function.Surjective ψ ∧
        (∀ d₀, ψ d₀ = 0 ↔ ∃ m, value P m = 0 ∧ δ m = d₀) ∧
        (∀ m, ψ (δ m) = 0 ↔ value P m = 0) ∧
        (∀ j, ∃ a, Test l₀ (CurveQuotient.atLabel ρ f hf y j) a) ∧
        (∀ j a, Test l₀ (CurveQuotient.atLabel ρ f hf y j) a →
            ∃ q : S →ₐ[F₀] L, p.e (weilUnit W q).val = regular l₀ (f y) a ∧
              ψ (of (CurveQuotient.atLabel ρ f hf y j)) = C.classOf L Bv (image μ C q) ∧
              (∀ i, (factor W p.σ q i).toMul.val = (dc (CurveQuotient.read ρ f hf y i a) : L)) ∧
              (factor W p.σ q j).toMul.val.order = 1 ∧
              ∀ i, i ≠ j → (factor W p.σ q i).toMul.val = 1) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  let _ := (expansion d).toAlgebra
  obtain ⟨_, _, H, p, _, hp, _, _, result⟩ := out
  intro Ω _ _ Bv hB p' hp' w
  have heq := hp p' hp'
  subst p'
  obtain ⟨⟨_, _, _, ⟨ψ, hψ, _⟩, every⟩, weights⟩ := result Bv hB w
  obtain ⟨_, onto, ker⟩ := every ψ hψ
  refine ⟨ψ, hψ, onto, ?_, ?_, fun _ => test_at _ (w _), ?_⟩
  · intro d₀
    rw [← AddMonoidHom.mem_ker, ker]
    rfl
  · intro m
    have hm := (weights ψ hψ).2.1 m
    rw [← hm]
    exact (map_eq_zero_iff _ (AddEquiv.injective _)).symm
  · intro j a ha
    obtain ⟨z, hz, hdiv⟩ := valuation_test p.e w ha
    obtain ⟨q, rfl⟩ := (weilUnit_bijective W).2 z
    have read : ∀ i, (factor W p.σ q i).toMul.val = (dc (CurveQuotient.read ρ f hf y i a) : L) := by
      intro i
      rw [factor_val, ← p.localRead_apply, hz, p.localRead_regular]
    obtain ⟨ord, rest⟩ := H.test j ha
    refine ⟨q, hz, hdiv ▸ hψ q, read, by rw [read, ord], ?_⟩
    intro i hi
    rw [read, rest i hi, map_one, map_one]

include hb in
theorem branch_parameter (hl : T.LocalData)
    (branch : ∃ α, ExactInertia ρ y (mirror (embed η) α))
    (hs : s ≠ 1) (inertia : ExactInertia ρ y s)
    (out : BranchConclusion η c h he ρ f hf C J W μ spanP π y d dc s b hb) :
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
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
      (Bv : ValuationSubring Ω), Dominates Bv →
      ∀ (p : Presentation ρ f hf (Fin n) y dc K (K ⊗[F₀] E₀)), Generic f ρ hf y K dc p →
      ∀ (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O),
      ∃ ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q K Bv,
        Induced W μ C Bv p.e w ψ ∧ Function.Surjective ψ ∧
        (∀ d₀, ψ d₀ = 0 ↔ ∃ m, value P m = 0 ∧ δ m = d₀) ∧
        (∀ m, ψ (δ m) = 0 ↔ value P m + value P (translate η s m) = 0) ∧
        (∀ j, ∃ a, Test l₀ (CurveQuotient.atLabel ρ f hf y j) a) ∧
        (∀ j a, Test l₀ (CurveQuotient.atLabel ρ f hf y j) a →
            ∃ q : S →ₐ[F₀] K, p.e (weilUnit W q).val = regular l₀ (f y) a ∧
              ψ (of (CurveQuotient.atLabel ρ f hf y j)) = C.classOf K Bv (image μ C q) ∧
              (∀ i, (factor W p.σ q i).toMul.val = (dc (CurveQuotient.read ρ f hf y i a) : L)) ∧
              (s • j = j → (factor W p.σ q j).toMul.val.order = 2) ∧
              (s • j ≠ j → (factor W p.σ q j).toMul.val.order = 1 ∧
                (factor W p.σ q (s • j)).toMul.val.order = 1) ∧
              ∀ i, i ≠ j → i ≠ s • j → (factor W p.σ q i).toMul.val = 1) := by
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
  obtain ⟨_, _, H, p, _, hp, _, _, _, _, result⟩ := out
  intro Ω _ _ _ _ Bv hB p' hp' w
  have heq := hp p' hp'
  subst p'
  obtain ⟨⟨_, _, _, ⟨ψ, hψ, _⟩, every⟩, weights⟩ := result Bv hB w
  obtain ⟨_, onto, _⟩ := every ψ hψ
  obtain ⟨ontoD, trace, _⟩ := weights ψ hψ
  have ker := kernel_from_trace η c h ρ f hf y hl spanP branch s hs inertia ψ b _ ontoD trace
  refine ⟨ψ, hψ, onto, ?_, ?_, fun _ => test_at _ (w _), ?_⟩
  · intro d₀
    rw [← AddMonoidHom.mem_ker, ker]
    rfl
  · intro m
    exact (trace m).1
  · intro j a ha
    obtain ⟨z, hz, hdiv⟩ := valuation_test p.e w ha
    obtain ⟨q, rfl⟩ := (weilUnit_bijective W).2 z
    have read : ∀ i, (factor W p.σ q i).toMul.val = (dc (CurveQuotient.read ρ f hf y i a) : L) := by
      intro i
      rw [factor_val, ← p.localRead_apply, hz, p.localRead_regular]
    obtain ⟨fixed, moved, _, rest⟩ := H.test j ha
    refine ⟨q, hz, hdiv ▸ hψ q, read, ?_, ?_, ?_⟩
    · intro e
      rw [read, fixed e]
    · intro e
      rw [read, read]
      exact moved e
    · intro i hi h'
      rw [read, rest i hi h', map_one, map_one]

end Liu1912.Cartan.Based.Xmin
