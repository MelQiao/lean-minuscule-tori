module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The torsor isomorphism of the regular cover. Closed points detect
coverage and disjointness of the open graphs. The graph identity itself
is an isomorphism of schemes, including over the generic point. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {U V : Scheme.{0}} {G : Type} [Group G]
    (p : V ⟶ U) (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)

/-- The component indexed by g sends y to the pair (y, g y). -/
def deckGraph (g : G) : V ⟶ pullback p p :=
  pullback.lift (𝟙 V) (τ g).asIso.hom (by rw [Category.id_comp, hτ])

theorem deckGraph_fst (g : G) : deckGraph p τ hτ g ≫ pullback.fst p p = 𝟙 V :=
  pullback.lift_fst ..

theorem deckGraph_snd (g : G) : deckGraph p τ hτ g ≫ pullback.snd p p = (τ g).asIso.hom :=
  pullback.lift_snd ..

variable [Etale p]

theorem deckGraph_open (g : G) : IsOpenImmersion (deckGraph p τ hτ g) := by
  have e : deckGraph p τ hτ g = pullback.diagonal p ≫
      pullback.map p p p p (𝟙 V) (τ g).asIso.hom (𝟙 U) (by simp) (by simp [hτ]) := by
    apply pullback.hom_ext <;> simp [deckGraph, pullback.map]
  rw [e]
  infer_instance

variable {K : Type} [Field K] [IsAlgClosed K] (π : U ⟶ Spec (.of K)) [LocallyOfFiniteType π]
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)

include π tor in
theorem deckGraph_closed (x : ↑(pullback p p)) (hx : IsClosed {x}) :
    ∃! g, x ∈ Set.range (deckGraph p τ hτ g) := by
  let a := pullback.fst p p
  let b := pullback.snd p p
  have eq : a ≫ p = b ≫ p := pullback.condition
  have := LocallyOfFiniteType.jacobsonSpace π
  have hc : IsClosed {p (a x)} := (a ≫ p).closedPoints_subset_preimage_closedPoints hx
  obtain ⟨g, hg, hu⟩ := tor (a x) hc (b x) (by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, eq])
  refine ⟨g, ⟨a x, ?_⟩, ?_⟩
  · let t := pointOfClosedPoint (a ≫ p ≫ π) x hx
    have ht : t ≫ a ≫ p ≫ π = 𝟙 _ := pointOfClosedPoint_comp _ _ _
    have ht₀ : t (IsLocalRing.closedPoint K) = x := pointOfClosedPoint_apply _ _ _ _
    have e : (t ≫ a) ≫ deckGraph p τ hτ g = t := by
      apply pullback.hom_ext
      · rw [Category.assoc, deckGraph_fst, Category.comp_id]
      · rw [Category.assoc, deckGraph_snd]
        apply ext_of_apply_closedPoint_eq (p ≫ π)
        · rw [Category.assoc, Category.assoc, ← Category.assoc (τ g).asIso.hom, hτ]
          exact ht
        · rw [Category.assoc, ← Category.assoc (pullback.snd p p), ← eq, Category.assoc a]
          exact ht
        · change (τ g).asIso.hom (a (t (IsLocalRing.closedPoint K))) = b (t (IsLocalRing.closedPoint K))
          rw [ht₀, hg]
    have eq₀ := congrArg (fun f : Spec (.of K) ⟶ pullback p p => f (IsLocalRing.closedPoint K)) e
    change deckGraph p τ hτ g (a (t (IsLocalRing.closedPoint K))) = t (IsLocalRing.closedPoint K) at eq₀
    rwa [ht₀] at eq₀
  · rintro k ⟨y, rfl⟩
    apply hu
    simp [a, b, ← Scheme.Hom.comp_apply, deckGraph_fst, deckGraph_snd]

include π tor in
theorem deckGraph_isIso : IsIso (Sigma.desc (f := fun _ : G => V) (deckGraph p τ hτ)) := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.fst p p ≫ p ≫ π)
  have op := deckGraph_open p τ hτ
  have disj : Pairwise (Function.onFun Disjoint (fun g => Set.range (deckGraph p τ hτ g))) := by
    intro g k h
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z, ⟨hz, hw⟩, hc⟩ := nonempty_inter_closedPoints (Z :=
      Set.range (deckGraph p τ hτ g) ∩ Set.range (deckGraph p τ hτ k))
      ⟨x, hx, hy⟩ ((deckGraph p τ hτ g).isOpenEmbedding.isOpen_range.inter
        (deckGraph p τ hτ k).isOpenEmbedding.isOpen_range).isLocallyClosed
    exact h ((deckGraph_closed p τ hτ π tor z hc).unique hz hw)
  have := isOpenImmersion_sigmaDesc (fun _ : G => V) (deckGraph p τ hτ) disj
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  obtain ⟨g, ⟨v, rfl⟩, _⟩ := deckGraph_closed p τ hτ π tor z hc
  refine (specializes_iff_mem_closure.mpr hz).mem_open
    (Sigma.desc (f := fun _ : G => V) (deckGraph p τ hτ)).opensRange.isOpen ?_
  exact ⟨Sigma.ι (fun _ : G => V) g v, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

end Liu1912.CurveScheme
