module

public import CurveCartanSection

/-! Construction 19.3(1) on an affine open trivializing ω.
The characteristic is evaluated on the diagram curve Z, in the W
quotient. The Cartan vector is given on the regular cover V. The
equation of the pair is imposed only on that open. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (base : ∀ g, (τ g).asIso.hom ≫ q = q)
    (E : Auxiliary q τ (diagram η) d₀ σ)

abbrev characteristic (P : RootPairing R ℂ M N) (π : X ⟶ Spec (.of ℂ)) (d₀ : Z ⟶ X) (S : X.Opens) :=
  letI := (constants (d₀ ≫ π) (d₀ ⁻¹ᵁ S)).toAlgebra
  weylRing P →ₐ[ℂ] Γ(Z, d₀ ⁻¹ᵁ S)

structure Pair (x : X) where
  U : X.Opens
  mem : x ∈ U
  affine : IsAffineOpen U
  h : characteristic P π d₀ U
  t : tensors (N := N) π q U
  over : ∀ b : weylRing P, sectionMap P π q U t b.val = E.pull U (h b)
  linear : ∀ g v, deckMap τ (stable_preimage τ q base U) g (evaluate P π q U t v) =
    evaluate P π q U t ((symmetries η g⁻¹).weightEquiv v)
  discriminant : Γ(X, U)
  disc_eq : d₀.app U discriminant = h (weylDisc P)

variable {η π base E} {x : X} (F : Pair η π base E x)

def Pair.fullValue : fullRing η →+* Γ(Z, d₀ ⁻¹ᵁ F.U) :=
  letI := (constants (d₀ ≫ π) (d₀ ⁻¹ᵁ F.U)).toAlgebra
  F.h.toRingHom.comp (restrictFull η).toRingHom

theorem Pair.full_over (b : fullRing η) :
    E.pull F.U (F.fullValue b) = sectionMap P π q F.U F.t b.val :=
  (F.over (restrictFull η b)).symm

theorem Pair.fixed (b : fullRing η) (g : GroupOf η) :
    deckMap τ (stable_preimage τ q base F.U) g (E.pull F.U (F.fullValue b)) =
      E.pull F.U (F.fullValue b) := by
  rw [F.full_over, section_move P π q F.U τ base (symmetries η) F.t g (F.linear g)]
  exact congrArg (sectionMap P π q F.U F.t) (show transport _ b.val = b.val from b.property g⁻¹)

variable [Finite Δ] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V] [Smooth π]
    (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include hdim tor in
theorem Pair.descends :
    ∃! h : fullRing η →+* Γ(X, F.U), ∀ b, d₀.app F.U (h b) = F.fullValue b := by
  have : Nonempty F.U := ⟨⟨x, F.mem⟩⟩
  exact E.descend F.U base (onto η) π hdim tor F.affine F.fullValue F.fixed

def Pair.toFrame :
    letI := action (symmetries η)
    Frame q τ (fullRing η) (Functions M) x :=
  letI := action (symmetries η)
  let h := (F.descends hdim tor).exists.choose
  let hh := (F.descends hdim tor).exists.choose_spec
  { U := F.U
    mem := F.mem
    h := h
    t := sectionMap P π q F.U F.t
    over := fun b => (F.full_over b).symm.trans
      ((congrArg (E.pull F.U) (hh b).symm).trans (E.pull_over _ _))
    stable := stable_preimage τ q base F.U
    move := fun g => section_move P π q F.U τ base (symmetries η) F.t g (F.linear g) }

theorem Pair.toFrame_disc :
    letI := action (symmetries η)
    (F.toFrame hdim tor).base (disc η) = X.presheaf.germ F.U x F.mem F.discriminant := by
  have := IsSchemeTheoreticallyDominant.of_isDominant d₀
  have e : (F.descends hdim tor).exists.choose (disc η) = F.discriminant :=
    d₀.app_injective _ (((F.descends hdim tor).exists.choose_spec _).trans F.disc_eq.symm)
  exact congrArg (X.presheaf.germ _ x F.mem).hom e

end Liu1912.Cartan.Based
