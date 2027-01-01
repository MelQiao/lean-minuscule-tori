module

public import CurveMinNatural
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-! Every Cartan-preserving permutation has a unique lift. An arbitrary
faithful group of diagram permutations therefore supplies the automorphisms
and acts on all the labels by the corresponding coordinate permutations. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    [P.IsRootSystem]

theorem index_ext (g h : P.Aut)
    (e : ∀ i, g.indexEquiv (ι i).val = h.indexEquiv (ι i).val) : g = h := by
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.toLinearMap_injective
  apply B.toWeightBasis.ext
  intro a
  obtain ⟨i, rfl⟩ := ι.surjective a
  rw [B.toWeightBasis_apply]
  change g.weightMap (P.root (ι i).val) = h.weightMap (P.root (ι i).val)
  rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply, e]

variable [P.IsCrystallographic] [Fintype R] [P.IsReduced] (c : Numbered B ι T)

include c in
theorem lift_diagram (p : Equiv.Perm (Fin r))
    (hp : ∀ i j, T.entry (p i) (p j) = T.entry i j) :
    ∃! g : P.Aut, ∀ i, g.indexEquiv (ι i).val = (ι (p i)).val := by
  let e : Equiv.Perm B.support := ι.symm.trans (p.trans ι)
  have he (i) : e (ι i) = ι (p i) := by simp [e]
  have ec (i j) : B.cartanMatrix (e i) (e j) = B.cartanMatrix i j := by
    obtain ⟨a, rfl⟩ := ι.surjective i
    obtain ⟨b, rfl⟩ := ι.surjective j
    rw [he, he]
    exact (c _ _).trans ((hp a b).trans (c a b).symm)
  let g := B.equivOfCartanMatrixEq B e ec
  have hg (i) : g.indexEquiv (ι i).val = (ι (p i)).val := by
    apply P.root.injective
    rw [← RootPairing.Hom.root_weightMap_apply]
    change B.toWeightBasis.equiv B.toWeightBasis e (P.root (ι i).val) = _
    rw [← B.toWeightBasis_apply, Module.Basis.equiv_apply, he, B.toWeightBasis_apply]
  refine ⟨g, hg, fun h hh => index_ext (ι := ι) h g ?_⟩
  exact fun i => (hh i).trans (hg i).symm

variable {Δ : Type} [Group Δ] (ρ : Δ →* Equiv.Perm (Fin r))

include c in
theorem lift_group (hr : Injective ρ)
    (hp : ∀ δ i j, T.entry (ρ δ i) (ρ δ j) = T.entry i j) :
    ∃ η : Δ →* P.Aut, Pinned η B ∧
      ∀ δ i, (η δ).indexEquiv (ι i).val = (ι (ρ δ i)).val := by
  choose g hg using fun δ => (lift_diagram c (ρ δ) (hp δ)).exists
  let η : Δ →* P.Aut := {
    toFun := g
    map_one' := by
      apply index_ext (ι := ι)
      intro i
      rw [hg, map_one]
      rfl
    map_mul' := by
      intro δ ε
      apply index_ext (ι := ι)
      intro i
      change (g (δ * ε)).indexEquiv (ι i).val =
        (g δ).indexEquiv ((g ε).indexEquiv (ι i).val)
      rw [hg, hg, hg, map_mul]
      rfl }
  refine ⟨η, ⟨?_, ?_⟩, hg⟩
  · intro δ ε h
    apply hr
    apply Equiv.ext
    intro i
    apply ι.injective
    apply Subtype.ext
    rw [← hg, ← hg, show g δ = g ε from h]
  · intro δ a ha
    obtain ⟨i, hi⟩ := ι.surjective ⟨a, ha⟩
    change (g δ).indexEquiv a ∈ B.support
    rw [← show (ι i).val = a from congrArg Subtype.val hi, hg]
    exact (ι _).property

include c in
theorem lift_labels (h : T.Checked) (hr : Injective ρ)
    (hp : ∀ δ i j, T.entry (ρ δ i) (ρ δ j) = T.entry i j) :
    ∃ η : Δ →* P.Aut, Pinned η B ∧
      (∀ δ i, (η δ).indexEquiv (ι i).val = (ι (ρ δ i)).val) ∧
      (letI := labelAction η c h
       ∀ δ t i, T.label ((SemidirectProduct.inr δ : GroupOf η) • t) (ρ δ i) = T.label t i) := by
  obtain ⟨η, H, he⟩ := lift_group c ρ hr hp
  refine ⟨η, H, he, ?_⟩
  let _ := labelAction η c h
  intro δ t i
  have hnode : H.nodes ι δ i = ρ δ i :=
    ι.injective (Subtype.ext ((H.index ι δ i).trans (he δ i)))
  rw [← hnode, diagram_all c h η H]

end Liu1912.Cartan.Based.Xmin
