module

public import ArrowOrdinaryAt
public import ArrowBranchAt
public import CurveAnySign

/-! One comparison for the fixed base parameter t, simultaneously
at every point above it. In the ramified case the comparison holds for
every square root, with the same reflection and the same generic μ. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase Curve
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

def AtParameter : Prop :=
  letI := labelAction η c h
  ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X ∧
    ∀ (y : Y) (hy : f y = x),
      (x ∈ U → ∃! dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧
        dc (completedPull f hy t) = PowerSeries.X ∧
        (∀ a, dc (completedPull f hy a) = d a) ∧
        OrdinaryConclusion η c h he ρ f hf C J W μ spanP π y (hy.symm ▸ d) dc) ∧
      (x ∉ U → (∃ u, completedPull f hy t = u ^ 2) ∧
        ∃! s : GroupOf η, s ≠ 1 ∧ Table.IsReflection (walls (embed η) B ι) s ∧
          ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ j, s • j = b.s j),
          ∀ u, completedPull f hy t = u ^ 2 →
            Irreducible u ∧ u ≠ -u ∧
            completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
            ∃! dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧
              dc u = PowerSeries.X ∧ (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
              BranchConclusion η c h he ρ f hf C J W μ spanP π y (hy.symm ▸ d) dc s b hb)

variable [Smooth π] [Smooth (f ≫ π)] (hdim : topologicalKrullDim X = 1)
  (reg : RegularPart f ρ U) {Z : Scheme.{0}} [Nonempty Z] (p : Z ⟶ U.toScheme)
  (i : Z ⟶ Y) [IsOpenImmersion i] (hi : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut Z) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)

include reg hdim hi hτ in
theorem at_parameter [NeZero r] (simple : ∀ i, Frame T (T.s i))
    (ready : Prepared η c h he ρ f hf agree C J W μ)
    (law : letI := labelAction η c h
      letI := transitive η c h he
      letI := quotient_integral ρ f hf (Fin n)
      ByLabel ρ f hf J.split (labelled c h))
    (hx : IsClosed {x})
    (src : letI := labelAction η c h
      letI := transitive η c h he
      ForParameter π f ρ hf p i τ T (walls (embed η) B ι) x t) :
    AtParameter η c h he ρ f hf C J W μ spanP π U x t := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  obtain ⟨d, ⟨hd, ht, all⟩, _⟩ := (show _ from src)
  refine ⟨d, ⟨hd, ht, ?_⟩, fun d' h' => h'.1.unique hd h'.2.1 ht⟩
  intro y hy
  subst x
  constructor
  · intro hu
    obtain ⟨_, _, dc, ⟨hdc, hc, pull, _, _, _, base⟩, _⟩ := (all y rfl).1 hu
    refine ⟨dc, ⟨hdc, hc, pull, ?_⟩, fun w hw => hw.1.unique hdc hw.2.1 hc⟩
    exact finish_ordinary η c h he ρ f hf agree C J W μ spanP π y d dc simple ready base
      (ordinary_from_chart c h spanP f agree C J d dc pull)
  · intro hu
    have signs := FixedBase.ForParameter.every_square π f hdim ρ hf p i hi τ hτ src reg hx hu
    obtain ⟨d', ⟨hd', ht', every⟩, _⟩ := signs
    have eq : d' = d := hd'.unique hd ht' ht
    subst d'
    obtain ⟨roots, s, ⟨hne, hs, e, b, hb, both⟩, _⟩ := every y rfl
    refine ⟨roots, s, ⟨hne, hs, e, b, hb, ?_⟩, ?_⟩
    · intro u hu'
      obtain ⟨irr, neg, inertia, dc, ⟨chart, hdc, _, _, _, _, base⟩, _⟩ := both u hu'
      have pull : ∀ a, dc (completedPull f (rfl : f y = f y) a) = discBaseChange (d a) := by
        rw [completedPull_rfl]
        exact chart.pull
      refine ⟨irr, neg, inertia, dc, ⟨chart.above, hdc, pull, ?_⟩,
        fun w hw => hw.1.unique chart.above hw.2.1 hdc⟩
      exact finish_ramified η c h he ρ f hf agree C J W μ spanP π y d dc s b hb simple ready base
        (Liu1912.Cartan.Based.Xmin.ramified_from_chart c h spanP ρ f hf agree C J d dc law s
          ((e s).mpr (.inr rfl)) b hb pull chart.inertia)
    · rintro s' ⟨hne', _, e', _⟩
      exact ((e s').mp ((e' s').mpr (.inr rfl))).resolve_left hne'

end Liu1912.Cartan.Based.Xmin
