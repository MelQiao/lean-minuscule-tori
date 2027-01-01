module

public import CurvePairValues
public import CurveAllSheets

/-! The W-characteristic equation after pullback to the pair of discs. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}

variable [Finite Δ] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V] [Smooth π]
    (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {i : V ⟶ Y} [IsOpenImmersion i] {f : Y ⟶ X} [AlgebraicGeometry.Surjective f]
    {sq : i ≫ f = q} {x : X} {y : Y} (F : Pair η π base E x)
    {v : Functions M →+* Y.presheaf.stalk y}

/-- For either the identity or the squaring base change, evaluate every
W-invariant in the upper disc by pulling its prescribed value along
the lift to the diagram cover. -/
theorem Pair.formal_weyl
    (H : letI := action (symmetries η)
      Reads i f sq (F.toFrame hdim tor) v) {aux : Y ⟶ Z} (ep : i ≫ aux = E.map)
    (af : aux ≫ d₀ = f) (hy : f y = x) {z : Z} (ea : aux y = z) {hz : d₀ z = x}
    {d : completedAt x ≃+* Quadratic.O} {dz : completedAt z ≃+* Quadratic.O}
    {dc : completedAt y ≃+* Quadratic.O} {r : Quadratic.O →+* Quadratic.O}
    (A : EtaleChoice π d₀ hz d dz) (pull : ∀ a, dc (completedPull f hy a) = r (d a))
    (b : weylRing P) :
    dc (algebraMap _ (completedAt y) (v b.val)) =
      r (dz (algebraMap _ (completedAt z) (Z.presheaf.germ (d₀ ⁻¹ᵁ F.U) z
        (show d₀ z ∈ F.U from hz.symm ▸ F.mem) (F.h b)))) := by
  rw [F.read_weyl hdim tor H ep ea hz, ← A.factor af hy ea pull]
  rw [completedPull, FormalMap.pull_affine]

end Liu1912.Cartan.Based

