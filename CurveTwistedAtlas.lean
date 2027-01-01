module

public import CurveTwistedFrame

/-! From frames for the pairs (auxiliary point, Cartan vector) in
Construction 19.3(1) to the hypotheses of the component argument.
The regular locus and simplicity are tested only on the base,
using the germ of the actual discriminant on each open. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct
open IsLocalRing

theorem spans_maximal {A : Type} [CommRing A] [IsDomain A] [ValuationRing A] (t : A)
    (hn : ¬ IsUnit t) (hs : t ∉ maximalIdeal A ^ 2) :
    Ideal.span {t} = maximalIdeal A := by
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)) (fun a ha => ?_)
  rw [Ideal.mem_span_singleton]
  obtain ⟨c, e | e⟩ := ValuationRing.cond t a
  · exact ⟨_, e.symm⟩
  · have hu : IsUnit c := by
      by_contra h
      apply hs
      rw [sq, ← e]
      exact Ideal.mul_mem_mul ha h
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    exact ⟨b, by rw [← e, mul_assoc, hb, mul_one]⟩

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (base : ∀ g, (τ g).asIso.hom ≫ q = q)
    (E : Auxiliary q τ (diagram η) d₀ σ)

section
variable {η π base E}

def Pair.germ {x : X} (F : Pair η π base E x) : X.presheaf.stalk x :=
  X.presheaf.germ F.U x F.mem F.discriminant

def overlapPull (q : V ⟶ X) (A B : X.Opens) :
    Γ(X, A ⊓ B) →+* Γ(V, (q ⁻¹ᵁ A) ⊓ (q ⁻¹ᵁ B)) := (q.app (A ⊓ B)).hom

def Pair.change {x x' : X} (F : Pair η π base E x) (J : Pair η π base E x') : Prop :=
  ∃ u : Γ(X, F.U ⊓ J.U)ˣ, ∀ v : M,
    V.presheaf.map (homOfLE (inf_le_left (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op
      (evaluate P π q F.U F.t v) =
    overlapPull q F.U J.U u.val *
      V.presheaf.map (homOfLE (inf_le_right (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op (evaluate P π q J.U J.t v)

end

structure Family (U : X.Opens) where
  pair : ∀ x : X, IsClosed {x} → Pair η π base E x
  change : ∀ x hx y hy, (pair x hx).change (pair y hy)
  regular : ∀ x hx, x ∈ U ↔ IsUnit (pair x hx).germ
  simple : ∀ x hx, (pair x hx).germ ∉ maximalIdeal (X.presheaf.stalk x) ^ 2

variable {η π base E} {U : X.Opens} (H : Family η π base E U)
variable [Finite Δ] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V] [Smooth π]
    (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

theorem Pair.overlap {x y : X} (F : Pair η π base E x) (J : Pair η π base E y)
    (e : F.change J) :
    letI := action (symmetries η)
    (F.toFrame hdim tor).overlap (linearRoot P) (J.toFrame hdim tor) := by
  obtain ⟨u, hu⟩ := e
  refine ⟨Units.map (overlapPull q F.U J.U).toMonoidHom u, fun a => ?_⟩
  have h := hu (P.root a)
  rw [← section_linear, ← section_linear] at h
  exact h

set_option maxHeartbeats 1400000 in
def Family.atlas :
    letI := action (symmetries η)
    Atlas q τ U (disc η) (linearRoot P) :=
  letI := action (symmetries η)
  { frame := fun x hx => (H.pair x hx).toFrame hdim tor
    transition := fun x hx y hy => Pair.overlap hdim tor _ _ (H.change x hx y hy)
    regular := fun x hx hu => by rw [Pair.toFrame_disc]; exact (H.regular x hx).mp hu
    simple := fun x hx hu => by
      have := LocallyOfFiniteType.isLocallyNoetherian π
      have := valuation_ring_stalk hdim.le (smooth_normal π hdim.le) x
      rw [Pair.toFrame_disc]
      exact spans_maximal _ (mt (H.regular x hx).mpr hu) (H.simple x hx) }

end Liu1912.Cartan.Based
