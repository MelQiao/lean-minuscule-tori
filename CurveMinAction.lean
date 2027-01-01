module

public import CurveMinCover

/-! Transport the true coweight action across the minuscule bijection.
For triality the diagram generator is oriented by its action on simple roots. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
    {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)

@[instance_reducible] def labelAction : MulAction (GroupOf η) (Fin n) :=
  letI := MulAction.compHom (Xmin P) (symmetries η)
  (labels c h).mulAction (GroupOf η)

theorem equivariant (g : GroupOf η) (t : Fin n) :
    letI := labelAction η c h
    labels c h (g • t) = symmetries η g • labels c h t := by
  exact (labels c h).apply_symm_apply _

theorem evaluation (t : Fin n) (i : Fin r) :
    P.root' (ι i).val (labels c h t).val = (T.label t i : ℂ) :=
  simple_value B ι T t i

theorem acts :
    letI := labelAction η c h
    ∀ j t, walls (embed η) B ι j • t = T.s j t := by
  let _ := labelAction η c h
  intro j t
  apply (labels c h).injective
  rw [equivariant, walls, mirror, restrict_action]
  apply Subtype.ext
  rw [show (RootPairing.weylGroup.ofIdx P (ι j).val).val =
    RootPairing.Equiv.reflection P (ι j).val from rfl, reflect_val]
  exact reflect_weight c h j t

theorem diagram_step (p : Fin r → Fin r) (d : Fin n → Fin n)
    (hp : Surjective p) (hd : ∀ t i, T.label (d t) (p i) = T.label t i)
    (δ : Δ) (he : ∀ i, (η δ).indexEquiv (ι i).val = (ι (p i)).val) :
    letI := labelAction η c h
    ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = d t := by
  let _ := labelAction η c h
  intro t
  apply (labels c h).injective
  have rest : symmetries η (SemidirectProduct.inr δ) = η δ :=
    SemidirectProduct.lift_inr _ _ _ _
  rw [equivariant, rest]
  apply Subtype.ext
  apply simple_ext B ι
  intro j
  obtain ⟨i, rfl⟩ := hp j
  rw [evaluation, hd, ← evaluation c h t i, ← he]
  exact (η δ).root'_coweightEquiv _ _

theorem outer (he : ∃ δ : Δ, ∀ i, (η δ).indexEquiv (ι i).val = (ι (T.perm i)).val) :
    letI := labelAction η c h
    ∃ g : GroupOf η, ∀ t, g • t = T.d t := by
  obtain ⟨δ, hδ⟩ := he
  exact ⟨SemidirectProduct.inr δ, diagram_step η c h T.perm T.d T.onto h.outer δ hδ⟩

theorem transitive (he : ∃ δ : Δ, ∀ i, (η δ).indexEquiv (ι i).val = (ι (T.perm i)).val) :
    letI := labelAction η c h
    MulAction.IsPretransitive (GroupOf η) (Fin n) := by
  let _ := labelAction η c h
  exact T.transitive _ (fun j => ⟨walls (embed η) B ι j, acts η c h j⟩) (outer η c h he)

theorem swap {ι₄ : Fin 4 ≃ B.support} (c₄ : Numbered B ι₄ D4.table)
    (δ : Δ) (he : ∀ i, (η δ).indexEquiv (ι₄ i).val = (ι₄ (#v[0,1,3,2].get i)).val) :
    letI := labelAction η c₄ Table.checked_D4
    ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = D4.swap t :=
  diagram_step η c₄ Table.checked_D4 _ _ (by unfold Surjective; decide +kernel)
    Table.swap_D4 δ he

end Liu1912.Cartan.Based.Xmin
