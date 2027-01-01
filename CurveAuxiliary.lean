module

public import CurveAtlasZero
public import CurveComponentRoot

/-! The second projection of the original regular-open cover. The
diagram group acts freely on closed fibres. This input is kept
separate from the Cartan coordinates and is used before restricting to
the Weyl group. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

structure Auxiliary {V X Z : Scheme.{0}} {G Δ : Type} [Group G] [Group Δ]
    (q : V ⟶ X) (τ : G →* Aut V) (δ : G →* Δ) (d₀ : Z ⟶ X) (σ : Δ →* Aut Z) where
  map : V ⟶ Z
  base : map ≫ d₀ = q
  move : ∀ g, (τ g).asIso.hom ≫ map = map ≫ (σ (δ g)).asIso.hom
  deck : ∀ g, (σ g).asIso.hom ≫ d₀ = d₀
  free : ∀ z : Z, IsClosed {d₀ z} → ∀ g, (σ g).asIso.hom z = z → g = 1

variable {X Y A V : Scheme.{0}} {G : Type} [Group G] {q : V ⟶ X} {τ : G →* Aut V}
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] {σ : Δ →* Aut Z}
    (E : Auxiliary q τ δ d₀ σ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [IsProper π] (hdim : topologicalKrullDim X = 1)
    (k : A ⟶ Y) [IsOpenImmersion k] (l : A ⟶ V) (hk : DenseRange k)
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] (sq : k ≫ f = l ≫ q)
    [Smooth (f ≫ π)] (hdimY : topologicalKrullDim Y ≤ 1)
    {J : Type} [Group J] (j : J →* G) (ρ : J →* Aut Y) (μ : J →* Aut A)
    (ek : ∀ g, k ≫ (ρ g).asIso.hom = (μ g).asIso.hom ≫ k)
    (el : ∀ g, (μ g).asIso.hom ≫ l = l ≫ (τ (j g)).asIso.hom)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

include E π hdim hk sq hdimY ek el hf in
theorem Auxiliary.kernel (y : Y) (hx : IsClosed {f y}) (g : J)
    (hg : (ρ g).asIso.hom y = y) : δ (j g) = 1 := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  exact auxiliary_kernel f ρ y π hdim hf hx (δ.comp j) d₀ σ E.deck E.free k hk μ ek
    (l ≫ E.map) (by rw [Category.assoc, E.base, sq])
    (fun h => by rw [← Category.assoc, el, Category.assoc, E.move, Category.assoc]; rfl)
    hdimY g hg

end Liu1912.Cartan
