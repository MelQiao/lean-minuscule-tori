module

public import CurveMinRelation

/-! Relation lattice and degree on the true integral labels. The statement
uses the full semidirect product and every root reflection. The finite
enumeration and the scaled coordinates occur only in the proof. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open FreeAbelianGroup

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

def value : Words (Integral P) →+ Lattice P := lift fun f => f.val

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)

def translate (g : GroupOf η) : Words (Integral P) →+ Words (Integral P) :=
  map fun f => symmetries η g • f

def relationPrime : AddSubgroup (Words (Integral P)) :=
  AddSubgroup.closure {m |
    (∃ g : GroupOf η, ∃ r, value P r = 0 ∧ m = translate η g r - r) ∨
    (value P m = 0 ∧ ∃ a t, m = t - translate η (mirror (embed η) a) t)}

def integralConclusion : Prop :=
  relationPrime η = (value P).ker ⊓ degree.ker ∧
  ∀ d : ℤ, ∃ m ∈ (value P).ker, degree m = d

theorem translate_value (g : GroupOf η) (m : Words (Integral P)) :
    value P (translate η g m) = (value P m).comp (rootAction (symmetries η g)⁻¹) := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => rw [translate, map_of_apply, value, lift_apply_of, lift_apply_of]; rfl
  | neg x ih => rw [map_neg, map_neg, ih, map_neg]; rfl
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add]; rfl

theorem upper : relationPrime η ≤ (value P).ker ⊓ degree.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro m (⟨g, r, hr, rfl⟩ | ⟨hm, a, t, ht⟩)
  · constructor
    · change value P (translate η g r - r) = 0
      rw [map_sub, translate_value, hr]
      simp
    · change degree (translate η g r - r) = 0
      rw [map_sub, translate, degree_map, sub_self]
  · refine ⟨hm, ?_⟩
    change degree m = 0
    rw [ht, map_sub, translate, degree_map, sub_self]

variable {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)

def rename : Words (Fin n) →+ Words (Integral P) := map (integralLabels c h)

theorem rename_surjective : Function.Surjective (rename c h) := by
  intro m
  refine ⟨map (integralLabels c h).symm m, ?_⟩
  exact on_letters ((rename c h).comp (map (integralLabels c h).symm)) (AddMonoidHom.id _)
    (by intro a; simp [rename]) m

theorem rename_degree (m : Words (Fin n)) : degree (rename c h m) = degree m :=
  on_letters (degree.comp (rename c h)) degree (by intro a; simp [rename]) m

theorem rename_value (m : Words (Fin n)) : value P (rename c h m) = integralValue c h m :=
  on_letters ((value P).comp (rename c h)) (integralValue c h)
    (by intro a; simp [rename, value, integralValue]) m

theorem rename_zero (m : Words (Fin n)) : value P (rename c h m) = 0 ↔ T.data.value m = 0 := by
  rw [rename_value, value_zero_iff]

theorem translate_rename (g : GroupOf η) (w : Fin n → Fin n)
    (hw : letI := labelAction η c h; ∀ t, g • t = w t) (m : Words (Fin n)) :
    rename c h (map w m) = translate η g (rename c h m) := by
  let _ := labelAction η c h
  refine on_letters ((rename c h).comp (map w)) ((translate η g).comp (rename c h)) ?_ m
  intro t
  simp only [AddMonoidHom.comp_apply, rename, translate, map_of_apply, ← hw,
    integral_label_equivariant]

variable (hd : ∃ δ, ∀ i, (η δ).indexEquiv (ι i).val = (ι (T.perm i)).val)

include hd in
theorem realize_move {w : Fin n → Fin n} (hw : T.Move id w) :
    letI := labelAction η c h
    ∃ g : GroupOf η, ∀ t, g • t = w t := by
  let _ := labelAction η c h
  induction hw with
  | one | other => exact ⟨1, fun t => one_smul _ _⟩
  | simple i => exact ⟨_, acts η c h i⟩
  | diagram => exact outer η c h hd
  | @mul x y hx hy ih jh =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨u, hu⟩ := jh
    exact ⟨g * u, fun t => by rw [mul_smul, hu, hg]; rfl⟩

theorem realize_reflection {w : Fin n → Fin n} (hw : T.Reflection w) :
    letI := labelAction η c h
    ∃ a : R, ∀ t, mirror (embed η) a • t = w t := by
  let _ := labelAction η c h
  induction hw with
  | simple i => exact ⟨(ι i).val, acts η c h i⟩
  | @conj i w hw ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨P.reflectionPerm (ι i).val a, ?_⟩
    intro t
    rw [mirror_conj, mul_smul, mul_smul, ha]
    change walls (embed η) B ι i • w (walls (embed η) B ι i • t) = _
    rw [acts, acts]
    rfl

include hd in
theorem lower :
    T.data.relPrime {w | T.Move id w} {s | T.Reflection s} ≤
      (relationPrime η).comap (rename c h) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro m (⟨w, hw, r, hr, rfl⟩ | ⟨hm, w, hw, t, ht⟩)
  · obtain ⟨g, hg⟩ := realize_move η c h hd hw
    apply AddSubgroup.subset_closure
    exact Or.inl ⟨g, rename c h r, (rename_zero c h r).mpr hr,
      by rw [map_sub, translate_rename η c h g w hg]⟩
  · obtain ⟨a, ha⟩ := realize_reflection η c h hw
    apply AddSubgroup.subset_closure
    exact Or.inr ⟨(rename_zero c h m).mpr hm, a, rename c h t,
      by rw [ht, map_sub, translate_rename η c h _ w ha]⟩

include c h hd in
theorem integral_result (hc : T.conclusion id) : integralConclusion η := by
  constructor
  · refine le_antisymm (upper η) ?_
    intro m hm
    obtain ⟨u, rfl⟩ := rename_surjective c h m
    apply lower η c h hd
    rw [hc.1]
    exact ⟨(rename_zero c h u).mp hm.1, (rename_degree c h u).symm.trans hm.2⟩
  · intro d
    obtain ⟨m, hm, he⟩ := hc.2 d
    exact ⟨rename c h m, (rename_zero c h m).mpr hm, (rename_degree c h m).trans he⟩

variable {η} (H : Pinned η B)

include H in
theorem integral_E6 {ι₆ : Fin 6 ≃ B.support} (c₆ : Numbered B ι₆ E6.table)
    (h₂ : 2 ∣ Nat.card Δ) : integralConclusion η :=
  integral_result η c₆ Table.checked_E6 (H.diagram_E6 c₆ h₂) E6.cyclic

include H in
theorem integral_D4 {ι₄ : Fin 4 ≃ B.support} (c₄ : Numbered B ι₄ D4.table)
    (h₃ : 3 ∣ Nat.card Δ) : integralConclusion η :=
  integral_result η c₄ Table.checked_D4 (H.diagram_D4 c₄ h₃) D4.cyclic

end Liu1912.Cartan.Based.Xmin
