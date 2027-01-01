module

public import CurvePairSymmetry
public import CurveFrameRatio
public import CurvePairInterface

/-! A section of the twisted Cartan quotient, read on an affine
differential atlas after passing to the given diagram cover. The two
rules on h are diagram equivariance and the transition law of a
degree-n differential for every degree-n Weyl invariant. Neither
the pair scheme nor a Cartan lift is part of these data. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}

structure Section (η : Δ →* P.Aut) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π) where
  h : ∀ x, characteristic P π d (F.U x)
  equiv : ∀ x a (b : weylRing P),
    deckMap σ (stable_preimage σ d deck (F.U x)) a (h x b) = h x (onW (η a⁻¹) b)
  weight : ∀ x y (S : X.Opens), IsAffineOpen S → ∀ (e : S ≤ F.U x) (f : S ≤ F.U y)
    (u : Γ(X, S)ˣ), DifferentialAtlas.read (F.frame y) f u.val =
      DifferentialAtlas.read (F.frame x) e 1 →
    ∀ n (b : weylRing P), Degree n b.val →
      DifferentialAtlas.res (d.preimage_mono f) (h y b) =
        (d.app S u.val) ^ n * DifferentialAtlas.res (d.preimage_mono e) (h x b)

namespace Section
variable (H : Section η π d σ deck F) {i j k : Chart F.U}

def value (i : Chart F.U) : characteristic P π d i.S :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ F.U i.src)).toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  let l : Γ(Z, d ⁻¹ᵁ F.U i.src) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ i.S) :=
    ⟨(DifferentialAtlas.res (d.preimage_mono i.le)).hom, restrict_constants _ _⟩
  l.comp (H.h i.src)

def morph (i : Chart F.U) : invRing P ⟶ Γ(Z, d ⁻¹ᵁ i.S) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  CommRingCat.ofHom (H.value i).toRingHom

def scalar (d : Z ⟶ X) (F : DifferentialAtlas π) {i j : Chart F.U} (f : i ⟶ j) :
    Γ(Z, d ⁻¹ᵁ i.S)ˣ :=
  Units.map (d.app i.S).hom.toMonoidHom (ratio F.frame f)

theorem weighted (f : i ⟶ j) :
    Weighted (H.morph j) (H.morph i) (auxRes d f) (scalar d F f) := by
  intro n b hb
  change DifferentialAtlas.res (d.preimage_mono (Chart.sub f))
    (DifferentialAtlas.res (d.preimage_mono j.le) (H.h j.src b)) = _
  rw [DifferentialAtlas.res_res]
  exact H.weight _ _ i.S i.aff i.le ((Chart.sub f).trans j.le) (ratio F.frame f)
    (ratio_spec _ _) n b hb

theorem scalar_id (d : Z ⟶ X) (F : DifferentialAtlas π) (i : Chart F.U) :
    scalar d F (𝟙 i) = 1 := by
  rw [scalar, ratio_id, map_one]

theorem scalar_comp (d : Z ⟶ X) (F : DifferentialAtlas π)
    {i j k : Chart F.U} (f : i ⟶ j) (g : j ⟶ k) :
    (scalar d F (f ≫ g)).val =
      auxRes d f (scalar d F g).val * (scalar d F f).val := by
  change d.app i.S (ratio F.frame (f ≫ g)).val = auxRes d f
    (d.app j.S (ratio F.frame g).val) * d.app i.S (ratio F.frame f).val
  rw [ratio_comp, map_mul]
  have e : res f ≫ d.app i.S = d.app j.S ≫ auxRes d f := d.naturality _
  exact congrArg (· * _) (congrArg (fun r : Γ(X, j.S) ⟶ Γ(Z, d ⁻¹ᵁ i.S) =>
    r (ratio F.frame g).val) e)

end Section

end Liu1912.Cartan.Based.PairGlue
