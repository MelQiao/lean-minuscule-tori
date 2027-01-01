module

public import ArrowData

/-! Ordinary places, p. 384. Every fibre chart and dominating
valuation gives the diagram for all divisors. The value on a single
label and on every formal sum is read in the integral lattice. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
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

def OrdinaryConclusion : Prop :=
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
  ∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧
    ∃ (H : Ordinary ρ f hf (Fin n) y π d dc)
      (D : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀)),
      Generic f ρ hf y L dc D ∧ (∀ D', Generic f ρ hf y L dc D' → D' = D) ∧
      Nonempty (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O) ∧
      (∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra F₀ Ω] [IsScalarTower F₀ L Ω],
        ReadsAll W J.split (labelled c h) μ C v D.σ Ω) ∧
      ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω) (hB : Dominates Bv)
        (w : (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)),
        let a := ordinaryAt c h spanP C Bv hB (specialize v J.split)
        Compared W μ C Bv D.e w (equivOfEquiv H.points).symm
          (a.trans (ordinaryQuotient c h spanP).symm) (Unramified.psi disc T)
          ((value P).ker.map δ) ∧
        ∀ ψ, Induced W μ C Bv D.e w ψ →
          Function.Surjective δ ∧ (∀ m, a (ψ (δ m)) = value P m) ∧
          ∀ wt : Integral P, a (ψ (of (point η c h ρ f hf y rfl wt))) = wt.val

theorem finish_ordinary [NeZero r] (simple : ∀ i, Frame T (T.s i))
    (ready : Prepared η c h he ρ f hf agree C J W μ)
    (src : letI := labelAction η c h
      letI := transitive η c h he
      ∃ H : Ordinary ρ f hf (Fin n) y π d dc, OrdinaryWeil π f ρ hf y H)
    (target : letI := LocallyOfFiniteType.isLocallyNoetherian π
      letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
      OrdinaryMatch c h f C J d dc) :
    OrdinaryConclusion η c h he ρ f hf C J W μ spanP π y d dc := by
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
  obtain ⟨H, _, D, hD, uniq, _⟩ := src
  obtain ⟨v, hv, _⟩ := target
  obtain ⟨split, law, prod⟩ := ready
  choose w₀ _ using H.discs
  have read (j : Fin n) a z :
      D.σ j (a ⊗ₜ[F₀] z) = algebraMap L L a * v ((genericSheet (n := n) ρ f hf agree) j z) := by
    change _ = _ * v.toRingHom _
    rw [hv]
    exact hD j a z
  refine ⟨v, hv, H, D, hD, uniq, ⟨w₀⟩, ?_, ?_⟩
  · intro Ω _ _ _ _
    exact reads_all W J.split _ _ μ prod C v D.σ read
  intro Ω _ _ Bv hB w a
  have result := ordinary_compare c h spanP W J.split _ μ prod C v H D read w Bv hB law
    split (simple 0)
  rw [integral_rel_image]
  refine ⟨result, fun ψ hψ => ?_⟩
  have step (m) : (equivOfEquiv H.points).symm (δ (rename c h m)) = m := by
    rw [integral_divisor, H.divisors]
  obtain ⟨surj, all⟩ := ordinary_weights c h spanP δ ψ _ a step (result.2.2.2.2 ψ hψ).1
  refine ⟨surj, all, ?_⟩
  intro wt
  have eq := all (of wt)
  rw [value, lift_apply_of, integralDivisor, map_of_apply] at eq
  exact eq

end Liu1912.Cartan.Based.Xmin
