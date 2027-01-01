module

public import CurveFullFibre
public import CurveRegularAffine
public import CurveCanonicalForms
public import CurvePairs

/-! The regular cover of Construction 19.3(1), specified by its
fibre products on affine charts, has the required étaleness and
simple transitivity. No hypotheses on connected components of V. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ} {U : X.Opens}

/-- The frames centred on the regular locus have been shrunk to lie
inside U. On them the entire inverse image is the affine scheme of pairs. -/
def CanonicalFamily.fibreProducts (H : CanonicalFamily η π base E U) : Prop :=
  ∀ x : X, ∀ hx : IsClosed {x}, x ∈ U →
    (H.pair x hx).U ≤ U ∧ (H.pair x hx).affinePairs

end

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
variable [Fintype R] [Module.Finite ℂ M] [P.IsCrystallographic] [P.IsReduced]
    (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {X V Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    {U : X.Opens} (p : V ⟶ U.toScheme) [LocallyOfFiniteType (p ≫ U.ι ≫ π)]
    (τ : GroupOf η →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    {d₀ : Z ⟶ X} [AlgebraicGeometry.IsFinite d₀] [Etale d₀] {σ : Δ →* Aut Z}
    (auxTor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (E : Auxiliary (p ≫ U.ι) τ (diagram η) d₀ σ)
    (H : CanonicalFamily η π (deck_over p τ hτ) E U)
    (ep : H.fibreProducts)

include B ι auxTor ep in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
theorem CanonicalFamily.cover :
    AlgebraicGeometry.IsFinite p ∧ Etale p ∧
    ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have := LocallyOfFiniteType.jacobsonSpace U.ι
  have : LocallyOfFiniteType ((p ≫ U.ι) ≫ π) := by rw [Category.assoc]; infer_instance
  have pair : AlgebraicGeometry.IsFinite p ∧ Etale p := by
    apply affine_cover
    intro x hx hU
    obtain ⟨le, hp⟩ := ep x hx hU
    let F := H.pair x hx
    exact ⟨F.U, F.mem, le, F.affine, hp.1, F.base_etale B ι hp⟩
  obtain ⟨_, _⟩ := pair
  refine ⟨inferInstance, inferInstance, fun y hy z hz => ?_⟩
  have hc : IsClosed {(p ≫ U.ι) y} := U.ι.closedPoints_subset_preimage_closedPoints hy
  let F := H.pair _ hc
  exact F.torsor B ι (ep _ hc (p y).property).2 auxTor y F.mem hc (fibre_closed p y hy)
    z (congrArg U.ι hz)


include B ι ep in
omit [AlgebraicGeometry.IsFinite d₀] [Etale d₀] [LocallyOfFiniteType (p ≫ U.ι ≫ π)] in
theorem CanonicalFamily.nonempty [AlgebraicGeometry.Surjective d₀] [Nonempty U] :
    Nonempty V := by
  have := LocallyOfFiniteType.jacobsonSpace π
  have hn : (U : Set X).Nonempty := by simpa using ‹Nonempty U›
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hn U.isOpen.isLocallyClosed
  let F := H.pair x hc
  have : Nonempty F.U := ⟨⟨x, F.mem⟩⟩
  have := nonempty_preimage d₀ F.U
  have inj := (F.weyl_invariant B ι (ep x hc hx).2).1
  by_contra hv
  have : (p ≫ U.ι) ⁻¹ᵁ F.U = ⊥ := by
    exact SetLike.ext fun y => False.elim (hv ⟨y⟩)
  have : Subsingleton Γ(V, (p ≫ U.ι) ⁻¹ᵁ F.U) :=
    CommRingCat.subsingleton_of_isTerminal (V.sheaf.isTerminalOfEqEmpty this)
  exact zero_ne_one (inj (Subsingleton.elim _ _))


end Liu1912.Cartan.Based
