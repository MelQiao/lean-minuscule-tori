module

public import CurveTwistedAtlas

/-! Full diagram equivariance on the W quotient. The discriminant
then has transition factor of degree |Φ| on the base. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

def onW (a : P.Aut) (b : weylRing P) : weylRing P := by
  refine ⟨transport a b.val, ?_⟩
  intro w
  change transport w.val (transport a b.val) = _
  let v : P.weylGroup := ⟨_, (weyl_normal P).conj_mem' w.val w.property a⟩
  have h : w.val * a = a * v.val := by
    change _ = a * (a⁻¹ * w.val * a)
    group
  have hv : transport v.val b.val = b.val := b.property v
  rw [← AlgHom.comp_apply, ← transport_mul, h, transport_mul, AlgHom.comp_apply, hv]

variable {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    [AlgebraicGeometry.IsIntegral Z] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V]
    {x : X} (F : Pair η π base E x)

theorem Pair.characteristic_move (a : Δ) (b : weylRing P) :
    deckMap σ (stable_preimage σ d₀ E.deck F.U) a (F.h b) =
      F.h (onW (η a⁻¹) b) := by
  let g : GroupOf η := SemidirectProduct.inr a
  have hi : symmetries η g⁻¹ = η a⁻¹ := by
    unfold g
    rw [← map_inv]
    exact SemidirectProduct.lift_inr _ _ _ _
  apply E.pull_injective F.U
  rw [show a = diagram η g from rfl, E.pull_move F.U base g, ← F.over, ← F.over,
      section_move P π q F.U τ base (symmetries η) F.t g (F.linear g), hi]
  rfl

end

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {x y : X} (F : Pair η π base E x) (J : Pair η π base E y)

theorem Pair.pulled_product :
    q.app F.U F.discriminant = ∏ a, evaluate P π q F.U F.t (P.root a) := by
  rw [← E.pull_over, F.disc_eq, ← F.over]
  change sectionMap P π q F.U F.t (∏ a, linearRoot P a) = _
  simp only [map_prod, linearRoot, section_linear]

theorem Pair.pulled_product_res {S : X.Opens} (e : S ≤ F.U) :
    q.app S (X.presheaf.map (homOfLE e).op F.discriminant) =
      ∏ a, V.presheaf.map (homOfLE (show q ⁻¹ᵁ S ≤ q ⁻¹ᵁ F.U from q.preimage_mono e)).op
        (evaluate P π q F.U F.t (P.root a)) := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply,
      F.pulled_product, map_prod]
  rfl

variable [AlgebraicGeometry.IsIntegral X] [Etale q] [Nonempty V] [TopologicalSpace.NoetherianSpace V]

theorem Pair.change_discriminant (u : Γ(X, F.U ⊓ J.U)ˣ)
    (hu : ∀ v : M,
      V.presheaf.map (homOfLE (inf_le_left (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op
        (evaluate P π q F.U F.t v) =
      overlapPull q F.U J.U u.val *
        V.presheaf.map (homOfLE (inf_le_right (a := q ⁻¹ᵁ F.U) (b := q ⁻¹ᵁ J.U))).op (evaluate P π q J.U J.t v)) :
      X.presheaf.map (homOfLE inf_le_left).op F.discriminant = u.val ^ Fintype.card R *
      X.presheaf.map (homOfLE inf_le_right).op J.discriminant := by
  have : IsDominant q := ⟨q.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant q
  apply q.app_injective _
  rw [map_mul, map_pow, F.pulled_product_res, J.pulled_product_res]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  exact hu (P.root a)

end

end Liu1912.Cartan.Based
