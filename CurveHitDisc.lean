module

public import CurveHitCocycle
public import CurvePairFamilies

/-! The discriminant is recovered on X from the equivariant
characteristic on Z. The simple-zero condition is tested on X.
It already excludes the identically zero section. -/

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

variable [Fintype R] (H : Section η π d σ deck F)

structure Discriminant where
  coeff : ∀ x, Γ(X, F.U x)
  pull : ∀ x, d.app (F.U x) (coeff x) = H.h x (weylDisc P)

def Section.simple : Prop :=
  ∀ x, ∀ b : Γ(X, F.U x), d.app (F.U x) b = H.h x (weylDisc P) →
    X.presheaf.germ (F.U x) x.val (F.mem x) b ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk x.val) ^ 2

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z] [Smooth π]
    [Finite Δ] [AlgebraicGeometry.IsFinite d] [AlgebraicGeometry.Surjective d] [Etale d]
    (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d z} → ∀ w : Z, d w = d z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include hdim tor in
theorem Section.has_discriminant : Nonempty (Discriminant H) := by
  have h (x) : ∃ c : Γ(X, F.U x), d.app (F.U x) c = H.h x (weylDisc P) := by
    have : Nonempty (F.U x) := ⟨⟨x.val, F.mem x⟩⟩
    have orbit : EtaleOrbit d σ := ⟨_, F.affine x, inferInstance, inferInstance, fun z _ => tor z⟩
    let _ := (d.app (F.U x)).hom.toAlgebra
    let _ := deckAction σ (stable_preimage σ d deck (F.U x))
    have := galois_sections σ d deck (F.affine x) (smooth_normal π hdim.le)
      (galois_of_open π d hdim σ deck orbit)
    apply Algebra.IsInvariant.isInvariant (A := Γ(X, F.U x)) (G := Δ) (H.h x (weylDisc P))
    intro a
    refine (H.equiv x a⁻¹ (weylDisc P)).trans ?_
    apply congrArg (H.h x)
    apply Subtype.ext
    exact (allRoots_fixed η) a⁻¹⁻¹
  choose c hc using h
  exact ⟨⟨c, hc⟩⟩

omit [AlgebraicGeometry.IsIntegral Z] [Smooth π] [Finite Δ]
  [Etale d] in
theorem Section.discriminant_unique (D J : Discriminant H) : D = J := by
  have := IsSchemeTheoreticallyDominant.of_isDominant d
  obtain ⟨a, ha⟩ := D
  obtain ⟨b, hb⟩ := J
  have : a = b := funext fun x => d.app_injective _ ((ha x).trans (hb x).symm)
  subst b
  rfl

end Liu1912.Cartan.Based.PairGlue
