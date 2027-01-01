module

public import ArrowWeights
public import ArrowCurve

/-! Use one cover, integral labelling and normalized splitting. Their
common origin in the given Hitchin parameter is part of the geometric
input. The Lean variable h below certifies the finite weight table.
The public specification uses just the group law and the prescribed
generic basis cocharacters. Prepared is derived internally. -/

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

abbrev WeilModel (S : Type) [CommRing S] [Algebra X.functionField S] : Type :=
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  Model F₀ S E₀

variable [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)

def Specifies : Prop :=
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  Defines W J.split (genericSheet (n := n) ρ f hf agree) (labelled c h) μ

def Prepared : Prop :=
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  Function.Bijective (sheets (genericSheet (n := n) ρ f hf agree)) ∧ GroupLaw W μ ∧
    Over W J.split (genericSheet (n := n) ρ f hf agree) (labelled c h) μ

theorem prepare
    (split : letI := labelAction η c h
             letI := transitive η c h he
             letI := quotient_integral ρ f hf (Fin n)
             letI := toBase_surjective ρ f hf (Fin n)
             letI := (genericPull l₀).toAlgebra
             Function.Bijective (sheets (genericSheet (n := n) ρ f hf agree)))
    (given : Specifies η c h he ρ f hf agree C J W μ) :
    Prepared η c h he ρ f hf agree C J W μ := by
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  exact ⟨split, given.1, recover_product W J.split μ _ _ split given⟩

end Liu1912.Cartan.Based.Xmin
