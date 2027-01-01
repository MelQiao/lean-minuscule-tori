module

public import CurveMinGraph
public import CurveMinAction

/-! Faithfulness and preservation of the base suffice for the indicated
diagram permutations. We use Cauchy's theorem and the finite diagrams. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut) (B : P.Base)

structure Pinned : Prop where
  faithful : Injective η
  stable : ∀ δ, Set.MapsTo (η δ).indexEquiv B.support B.support

variable {η B}
namespace Pinned

variable (H : Pinned η B) {r : ℕ} (ι : Fin r ≃ B.support)

def nodes (δ : Δ) (i : Fin r) : Fin r :=
  ι.symm ⟨(η δ).indexEquiv (ι i).val, H.stable δ (ι i).property⟩

theorem index (δ : Δ) (i : Fin r) :
    (ι (H.nodes ι δ i)).val = (η δ).indexEquiv (ι i).val := by
  rw [nodes, ι.apply_symm_apply]

theorem injective (δ : Δ) : Injective (H.nodes ι δ) := by
  intro i j h
  apply ι.injective
  apply Subtype.ext
  apply (η δ).indexEquiv.injective
  rw [← H.index, ← H.index, h]

theorem one (i : Fin r) : H.nodes ι 1 i = i := by
  apply ι.injective
  apply Subtype.ext
  rw [H.index, map_one]
  rfl

theorem mul (δ ε : Δ) (i : Fin r) :
    H.nodes ι (δ * ε) i = H.nodes ι δ (H.nodes ι ε i) := by
  apply ι.injective
  apply Subtype.ext
  rw [H.index, H.index, H.index, map_mul]
  rfl

variable [P.IsRootSystem]

theorem faithful_nodes : Injective (H.nodes ι) := by
  intro δ ε e
  apply H.faithful
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.toLinearMap_injective
  apply B.toWeightBasis.ext
  intro a
  obtain ⟨i, rfl⟩ := ι.surjective a
  rw [B.toWeightBasis_apply]
  change (η δ).weightMap (P.root (ι i).val) = (η ε).weightMap (P.root (ι i).val)
  rw [RootPairing.Hom.root_weightMap_apply, RootPairing.Hom.root_weightMap_apply,
    ← H.index, ← H.index, e]

include H ι in
theorem prime_symmetry (q : ℕ) [Fact q.Prime] (hd : q ∣ Nat.card Δ) :
    ∃ δ : Δ, δ ^ q = 1 ∧ ¬∀ i, H.nodes ι δ i = i := by
  have := Finite.of_injective _ (H.faithful_nodes ι)
  obtain ⟨δ, hδ⟩ := exists_prime_orderOf_dvd_card' q hd
  obtain ⟨hp, hn⟩ := orderOf_eq_prime_iff.mp hδ
  refine ⟨δ, hp, fun h => hn (H.faithful_nodes ι ?_)⟩
  exact funext fun i => (h i).trans (H.one ι i).symm

variable [P.IsCrystallographic]
variable {ι}

omit [P.IsRootSystem] in
theorem cartan {n : ℕ} [NeZero n] {k : ℤ} {T : Table n r k}
    (c : Numbered B ι T) (δ : Δ) (i j : Fin r) :
    T.entry (H.nodes ι δ i) (H.nodes ι δ j) = T.entry i j := by
  rw [← c, ← c, H.index, H.index]
  apply (Int.cast_injective (α := ℂ))
  change (algebraMap ℤ ℂ) _ = (algebraMap ℤ ℂ) _
  rw [P.algebraMap_pairingIn, P.algebraMap_pairingIn]
  exact RootPairing.Hom.pairing (η δ).toHom

include H in
theorem diagram_E6 {ι₆ : Fin 6 ≃ B.support} (c : Numbered B ι₆ E6.table)
    (hd : 2 ∣ Nat.card Δ) :
    ∃ δ, ∀ i, (η δ).indexEquiv (ι₆ i).val = (ι₆ (E6.table.perm i)).val := by
  obtain ⟨δ, _, hn⟩ := H.prime_symmetry ι₆ 2 hd
  have he := (Table.E6_graph _ (H.injective ι₆ δ) (H.cartan c δ)).resolve_left hn
  exact ⟨δ, fun i => by rw [← H.index, he]⟩

include H in
theorem diagram_D4 {ι₄ : Fin 4 ≃ B.support} (c : Numbered B ι₄ D4.table)
    (hd : 3 ∣ Nat.card Δ) :
    ∃ δ, ∀ i, (η δ).indexEquiv (ι₄ i).val = (ι₄ (D4.table.perm i)).val := by
  obtain ⟨δ, hp, hn⟩ := H.prime_symmetry ι₄ 3 hd
  have h3 (i) : H.nodes ι₄ δ (H.nodes ι₄ δ (H.nodes ι₄ δ i)) = i := by
    rw [← H.mul, ← H.mul, ← pow_two, ← pow_succ, hp, H.one]
  rcases (Table.D4_graph _ (H.cartan c δ) h3).resolve_left hn with he | he
  · exact ⟨δ, fun i => by rw [← H.index, he]⟩
  · exact ⟨δ * δ, fun i => by rw [← H.index, H.mul, he]⟩

include H in
theorem swap_D4 {ι₄ : Fin 4 ≃ B.support} (c : Numbered B ι₄ D4.table)
    (hd : 6 ∣ Nat.card Δ) :
    ∃ δ, ∀ i, (η δ).indexEquiv (ι₄ i).val = (ι₄ (#v[0,1,3,2].get i)).val := by
  obtain ⟨γ, hγ⟩ := H.diagram_D4 c (dvd_trans (by decide : 3 ∣ 6) hd)
  obtain ⟨δ, hp, hn⟩ := H.prime_symmetry ι₄ 2 (dvd_trans (by decide : 2 ∣ 6) hd)
  have h2 (i) : H.nodes ι₄ δ (H.nodes ι₄ δ i) = i := by
    rw [← H.mul, ← pow_two, hp, H.one]
  rcases (Table.D4_flip _ (H.cartan c δ) h2).resolve_left hn with he | he | he
  · exact ⟨δ, fun i => by rw [← H.index, he]⟩
  · refine ⟨γ * δ, fun i => ?_⟩
    rw [map_mul]
    change (η γ).indexEquiv ((η δ).indexEquiv (ι₄ i).val) = _
    rw [← H.index ι₄ δ, hγ, he]
  · refine ⟨γ * (γ * δ), fun i => ?_⟩
    rw [map_mul, map_mul]
    change (η γ).indexEquiv ((η γ).indexEquiv ((η δ).indexEquiv (ι₄ i).val)) = _
    rw [← H.index ι₄ δ, hγ, hγ, he]

end Pinned
end Liu1912.Cartan.Based.Xmin
