module

public import TargetCharts

/-! The same charts (and, at a branch, the same reflection) simultaneously
give the source presentation and the target comparison. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal Curve
open CurveScheme.FixedBase

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {H : Type} [Group H] [Finite H] (ρ : H →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  [MulAction H (Fin n)] [MulAction.IsPretransitive H (Fin n)]
  [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)

variable (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (U : X.Opens) (simple : Fin r → H)

/-- Joint comparison at a prescribed base parameter t. -/
def Joint (x : X) (t : completedAt x) : Prop :=
  letI := LocallyOfFiniteType.isLocallyNoetherian π
  letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X ∧
    ∀ (y : Y) (hy : f y = x),
      (x ∈ U → ∃ dc : completedAt y ≃+* O,
        ComplexDisc (f ≫ π) y dc ∧ dc (completedPull f hy t) = PowerSeries.X ∧
        (∃ S : Ordinary ρ f hf (Fin n) y π (hy.symm ▸ d) dc, OrdinaryWeil π f ρ hf y S) ∧
        OrdinaryMatch c h f C J (hy.symm ▸ d) dc) ∧
      (x ∉ U → ∃ s : H, s ≠ 1 ∧ Table.IsReflection simple s ∧
        ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ j, s • j = b.s j)
          (u : completedAt y) (dc : completedAt y ≃+* O),
          ComplexDisc (f ≫ π) y dc ∧ Irreducible u ∧ dc u = PowerSeries.X ∧
          completedPull f hy t = u ^ 2 ∧
          completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
          (∃ S : Reflected ρ f hf (Fin n) y π (hy.symm ▸ d) dc s, RamifiedWeil π f ρ hf y b hb S) ∧
          RamifiedMatch c h spanP f C J (hy.symm ▸ d) dc b)

variable [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  (law : ByLabel ρ f hf J.split (labelled c h))
  {Z : Scheme.{0}} (p : Z ⟶ U.toScheme) (i : Z ⟶ Y) (τ : H →* Aut Z)

include agree law in
theorem joint_of_source (x : X) (t : completedAt x)
    (src : ForParameter π f ρ hf p i τ T simple x t) :
    Joint c h spanP ρ f hf C J π U simple x t := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨d, ⟨hd, ht, atY⟩, _⟩ := src
  refine ⟨d, ⟨hd, ht, ?_⟩, fun d' h' => h'.1.unique hd h'.2.1 ht⟩
  intro y hy
  subst x
  constructor
  · intro hu
    obtain ⟨_, _, dc, ⟨hdc, hdc', pull, _, _, _, src'⟩, _⟩ := (atY y rfl).1 hu
    exact ⟨dc, hdc, hdc', src', ordinary_from_chart c h spanP f agree C J d dc pull⟩
  · intro hu
    obtain ⟨s, ⟨hne, hs, e, b, hb, u, dc, hc, irr, hx, sq, _, _, pull, inertia,
      sign, _, _, _, _, _, _, src'⟩, _⟩ := (atY y rfl).2 hu
    refine ⟨s, hne, hs, e, b, hb, u, dc, hc, irr, hx, sq, sign, src', ?_⟩
    exact ramified_from_chart c h spanP ρ f hf agree C J d dc law s
      ((e _).mpr (.inr rfl)) b hb pull inertia

end Liu1912.Cartan.Based.Xmin
