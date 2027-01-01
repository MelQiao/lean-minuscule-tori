module

public import CurvePairRestriction
public import CurveRegularPairs

/-! Bridge input. For f : i ⟶ k the frame ratio u is chosen with
dz_i = u dz_k, so the restriction of the k-coordinate is u times
the i-coordinate. Only the linear variables need to be checked. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
    {X Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    {D : Data O d} (A : Deck D (σ.comp (diagram η)) (fun g => deck (diagram η g)))

structure Coordinates where
  h : ∀ i : Chart O, characteristic P π d i.S
  t : ∀ i, CommRingCat.of (Functions M) ⟶ D.B i
  product : ∀ i,
    letI := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
    IsPushout (CommRingCat.ofHom (h i).toRingHom)
      (CommRingCat.ofHom (algebraMap (weylRing P) (Functions M))) (D.j i) (t i)
  linear : ∀ (i : Chart O) g (v : M),
    A.a i g (t i (SymmetricAlgebra.ι ℂ M v)) =
      t i (SymmetricAlgebra.ι ℂ M ((symmetries η g⁻¹).weightEquiv v))
  frame : ∀ i : Chart O, DifferentialFrame π i.S
  change : ∀ {i k : Chart O} (f : i ⟶ k),
    letI := (constants π i.S).toAlgebra
    ∃ u : Γ(X, i.S)ˣ,
      KaehlerDifferential.D ℂ Γ(X, i.S) (frame i).z =
        u.val • KaehlerDifferential.D ℂ Γ(X, i.S) (res f (frame k).z) ∧
      ∀ v : M, D.r f (t k (SymmetricAlgebra.ι ℂ M v)) =
        D.j i (d.app i.S u.val) * t i (SymmetricAlgebra.ι ℂ M v)

variable [Fintype R] {η π deck A} (C : Coordinates η π deck A)

structure Centers (U : X.Opens) where
  idx : ∀ x : X, IsClosed {x} → Chart O
  mem : ∀ x hx, x ∈ (idx x hx).S
  disc : ∀ x hx, Γ(X, (idx x hx).S)
  disc_eq : ∀ x hx, d.app (idx x hx).S (disc x hx) = C.h (idx x hx) (weylDisc P)
  regular : ∀ x hx, x ∈ U ↔ IsUnit (X.presheaf.germ (idx x hx).S x (mem x hx) (disc x hx))
  simple : ∀ x hx, X.presheaf.germ (idx x hx).S x (mem x hx) (disc x hx) ∉
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2
  shrunk : ∀ x hx, x ∈ U → (idx x hx).S ≤ U ∧ IsUnit (disc x hx)

end Liu1912.Cartan.Based.PairGlue
