module

public import ArrowSubstitution
public import ArrowParameter

/-! Extract the actual maps to be compared in two different choices.
The witnesses come from the unique source charts, and the specification
tests every meromorphic representative. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase Curve
open CurveFibre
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
variable {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {y : Y} (v : completedAt y ≃+* O)
  {D : Type} [Field D] [Algebra X.functionField D] [Algebra D L]
  {Ω : Type} [Field Ω] [Algebra D Ω] (Bv : ValuationSubring Ω)

abbrev FibreDiv (y : Y) :=
  letI := labelAction η c h
  Words (CurveFibre.Points l₀ (f y))

/-- The data used for transport, extracted from either local conclusion. -/
def Realizes (ψ : FibreDiv η c h ρ f hf y →+ C.Q D Bv) : Prop :=
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  letI := toBase_finite ρ f hf (Fin n)
  letI := CurveFibre.finite_support l₀ (x := f y)
  Function.Surjective (fun q : S →ₐ[F₀] D => image μ C q) ∧
  ψ.ker = (value P).ker.map (integralDivisor η c h ρ f hf y rfl) ∧
  ∃ P₀ : Presentation ρ f hf (Fin n) y v D (D ⊗[F₀] E₀),
    Generic f ρ hf y D v P₀ ∧
    (∀ {a b}, (∀ j, P₀.σ j a = P₀.σ j b) → a = b) ∧
    ∃ w : (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O), Induced W μ C Bv P₀.e w ψ

variable [Algebra X.functionField Y.functionField]
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))
  (spanP : Function.Surjective (value P)) (π : X ⟶ Spec (.of ℂ))
  [LocallyOfFiniteType π] (d : completedAt (f y) ≃+* O)

theorem ordinary_realized (o : OrdinaryConclusion η c h he ρ f hf C J W μ spanP π y d v) :
    letI := (expansion d).toAlgebra
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω), Dominates Bv →
      ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q L Bv, Realizes η c h he ρ f hf C W μ v Bv ψ := by
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  let _ := (expansion d).toAlgebra
  intro Ω _ _ Bv hB
  obtain ⟨_, _, H, P₀, gen, _, ⟨w⟩, _, all⟩ := o
  obtain ⟨⟨_, hit, _, ⟨ψ, hψ, _⟩, exactness⟩, _⟩ := all Bv hB w
  exact ⟨ψ, hit, (exactness ψ hψ).2.2, P₀, gen, fun hh => P₀.ordinary_ext H hh, w, hψ⟩

theorem ramified_realized (s : GroupOf η) (b : Branch T) (hb : letI := labelAction η c h; ∀ j, s • j = b.s j)
    (o : BranchConclusion η c h he ρ f hf C J W μ spanP π y d v s b hb) :
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
      (Bv : ValuationSubring Ω), Dominates Bv →
      ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q K Bv, Realizes η c h he ρ f hf C W μ v Bv ψ := by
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
  intro Ω _ _ _ _ Bv hB
  obtain ⟨_, _, H, P₀, gen, _, ⟨w⟩, _, act, _, all⟩ := o
  obtain ⟨⟨_, hit, _, ⟨ψ, hψ, _⟩, exactness⟩, _⟩ := all Bv hB w
  exact ⟨ψ, hit, (exactness ψ hψ).2.2, P₀, gen, fun hh => P₀.ramified_ext H hh, w, hψ⟩

end Liu1912.Cartan.Based.Xmin
