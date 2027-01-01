module

public import ArrowChanges

/-! Extract the map in any charts with the prescribed parameters.
No matching of two outputs up to an arbitrary isomorphism is used. -/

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
  [LocallyOfFiniteType π] (U : X.Opens) (x : X) (t : completedAt x)
  {y : Y} (hy : f y = x) (d : completedAt x ≃+* O) (v : completedAt y ≃+* O)
  (atT : AtParameter η c h he ρ f hf C J W μ spanP π U x t)
  (hd : ComplexDisc π x d) (ht : d t = PowerSeries.X)
  (hv : ComplexDisc (f ≫ π) y v)

include atT hd ht hv in
theorem at_split (hu : x ∈ U) (hx : v (completedPull f hy t) = PowerSeries.X) :
    (∀ a, v (completedPull f hy a) = d a) ∧
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := (expansion d).toAlgebra
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω), Dominates Bv →
      ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q L Bv, Realizes η c h he ρ f hf C W μ v Bv ψ := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  subst x
  let _ := labelAction η c h
  obtain ⟨d₀, ⟨hd₀, ht₀, above⟩, _⟩ := atT
  have heq : d₀ = d := hd₀.unique hd ht₀ ht
  subst d₀
  obtain ⟨v₀, ⟨hv₀, hx₀, pull, result⟩, _⟩ := (above y rfl).1 hu
  have heq : v₀ = v := hv₀.unique hv hx₀ hx
  subst v₀
  exact ⟨pull, fun Bv hB => ordinary_realized η c h he ρ f hf C W μ v J spanP π d result Bv hB⟩

include atT hd ht hv in
theorem at_branch (hu : x ∉ U) (u : completedAt y) (hs : completedPull f hy t = u ^ 2)
    (hx : v u = PowerSeries.X) :
    (∀ a, v (completedPull f hy a) = discBaseChange (d a)) ∧
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
      (Bv : ValuationSubring Ω), Dominates Bv →
      ∃ ψ : FibreDiv η c h ρ f hf y →+ C.Q K Bv, Realizes η c h he ρ f hf C W μ v Bv ψ := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  subst x
  let _ := labelAction η c h
  obtain ⟨d₀, ⟨hd₀, ht₀, above⟩, _⟩ := atT
  have heq : d₀ = d := hd₀.unique hd ht₀ ht
  subst d₀
  obtain ⟨_, s, ⟨_, _, _, b, hb, both⟩, _⟩ := (above y rfl).2 hu
  obtain ⟨_, _, _, v₀, ⟨hv₀, hx₀, pull, result⟩, _⟩ := both u hs
  have heq : v₀ = v := hv₀.unique hv hx₀ hx
  subst v₀
  exact ⟨pull, fun Bv hB => ramified_realized η c h he ρ f hf C W μ v J spanP π d
    s b hb result Bv hB⟩

end Liu1912.Cartan.Based.Xmin
