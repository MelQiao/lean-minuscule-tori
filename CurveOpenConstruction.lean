module

public import CurvePairModel
public import CurveQuotientProper
public import CurveMinSpan
public import CurveIntegralExact

/-! The pair equations give rise to the source, including a smooth
proper model, without prior extension or connectedness data. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]
    [Finite Δ] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {X V Z : Scheme.{0}}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [Nonempty U]
    [LocallyOfFiniteType (p ≫ U.ι ≫ π)]
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀]
    [ConnectedSpace Z] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : CanonicalFamily η π (deck_over p τ hτ) E U)
    (hpairs : H.fibreProducts) (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus)
    {n : ℕ} [NeZero n] {m : ℤ} {T : Table n r m} (c : Xmin.Numbered B ι T)
    (h : T.Checked) (hl : T.LocalData)
    (diagram_step : ∃ δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
    {o : Fin r} {l : Fin r → ℕ} (path : EdgePaths T o l)


def FromPairs (hdim : topologicalKrullDim X = 1)
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w) : Prop :=
  ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (i : V ⟶ Y) (_ : IsOpenImmersion i)
    (_ : Smooth (f ≫ π)) (_ : IsProper (f ≫ π)),
    DenseRange i ∧ i ≫ f = p ≫ U.ι ∧ AlgebraicGeometry.IsFinite f ∧
    SourceComparison η B ι (f ≫ π) π p i τ hτ E H c h hdim auxTor

include hpairs hg hl diagram_step path in
set_option maxHeartbeats 2400000 in
theorem source_of_open_pairs : FromPairs η B ι π p τ hτ E H c h hdim auxTor := by
  have : Nonempty R := ⟨(ι o).val⟩
  obtain ⟨_, Y, f, i, oi, hi, sq, hf, sm, pr⟩ :=
    compactify_pairs η B ι π hdim p τ hτ auxTor E H hpairs hg
  have hp : p ≫ U.ι ≫ π = i ≫ f ≫ π := by rw [← Category.assoc i, sq, Category.assoc]
  exact ⟨Y, f, i, oi, sm, pr, hi, sq, hf,
    source_of_construction η B ι (f ≫ π) π hdim p i hi hp τ hτ auxTor E H hpairs hg
      c h hl diagram_step path⟩

end Liu1912.Cartan.Based
