module

public import CurveRootGroup

/-! The exchange argument for the chosen simple system. An element
of its reflection group preserving the positive roots is the identity. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {G : Type} [Group G] (φ : P.weylGroup →* G)
variable (B : P.Base) {l : ℕ} (ι : Fin l ≃ B.support)

def word (v : List (Fin l)) : G := (v.map (walls φ B ι)).prod

theorem word_cons (i : Fin l) (v : List (Fin l)) :
    word φ B ι (i :: v) = walls φ B ι i * word φ B ι v := rfl

theorem exists_word {g : G} (hg : g ∈ Subgroup.closure (Set.range (walls φ B ι))) :
    ∃ v, word φ B ι v = g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left g hg y _ ih =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := ih
    exact ⟨i :: v, rfl⟩
  | inv_mul_cancel g hg y _ ih =>
    obtain ⟨i, rfl⟩ := hg
    obtain ⟨v, rfl⟩ := ih
    rw [wall_inverse]
    exact ⟨i :: v, rfl⟩

variable [MulAction G R] (act : ∀ a b, mirror φ a • b = P.reflectionPerm a b)

include act in
theorem word_mirror (v : List (Fin l)) (a : R) :
    mirror φ (word φ B ι v • a) * word φ B ι v = word φ B ι v * mirror φ a := by
  induction v with
  | nil => simp [word]
  | cons i v ih =>
    rw [word_cons, mul_smul, ← mul_assoc]
    change mirror φ (mirror φ (ι i) • _) * mirror φ (ι i) * _ = _
    rw [intertwine φ act, mul_assoc, ih, ← mul_assoc]
    rfl

variable [Finite R] [P.IsCrystallographic] [P.IsReduced]

include act in
theorem shorten (v : List (Fin l)) (a : R)
    (ha : B.IsPos a) (hn : ¬ B.IsPos (word φ B ι v • a)) :
    ∃ t : List (Fin l), t.length < v.length ∧ word φ B ι t = word φ B ι v * mirror φ a := by
  induction v with
  | nil => exact (hn (by simpa [word] using ha)).elim
  | cons i v ih =>
    by_cases hp : B.IsPos (word φ B ι v • a)
    · have e : word φ B ι v • a = (ι i).val := by
        by_contra h
        apply hn
        rw [word_cons, mul_smul, wall_action φ B ι act]
        exact hp.reflectionPerm (ι i).property h
      have h := word_mirror φ B ι act v a
      rw [e] at h
      refine ⟨v, by simp, ?_⟩
      rw [word_cons, mul_assoc, ← h, ← mul_assoc]
      change _ = mirror φ (ι i) * mirror φ (ι i) * _
      rw [mirror_square, one_mul]
    · obtain ⟨t, ht, et⟩ := ih hp
      exact ⟨i :: t, by simpa using ht, by rw [word_cons, word_cons, et, mul_assoc]⟩

include act in
theorem preserve_positive (g : G) (hg : g ∈ Subgroup.closure (Set.range (walls φ B ι)))
    (hp : ∀ a : R, B.IsPos (g • a) ↔ B.IsPos a) : g = 1 := by
  classical
  have ex : ∃ n, ∃ v : List (Fin l), v.length = n ∧ word φ B ι v = g := by
    obtain ⟨v, h⟩ := exists_word φ B ι hg
    exact ⟨_, v, rfl, h⟩
  obtain ⟨v, hl, hv⟩ := Nat.find_spec ex
  cases v with
  | nil => exact hv.symm
  | cons i v =>
    let a := g⁻¹ • (ι i).val
    have ha : g • a = (ι i).val := smul_inv_smul _ _
    have hpos := (hp a).mp (ha.symm ▸ B.isPos_of_mem_support (ι i).property)
    have e : word φ B ι v • a = P.reflectionPerm (ι i).val (ι i).val := by
      rw [← hv, word_cons, mul_smul, wall_action φ B ι act] at ha
      exact (P.reflectionPerm (ι i).val).injective
        (ha.trans (P.reflectionPerm_self _ _).symm)
    have hn : ¬B.IsPos (word φ B ι v • a) := by
      rw [e]
      exact fun h => (RootPairing.Base.IsPos.neg_iff_not B (ι i).val).mp h
        (B.isPos_of_mem_support (ι i).property)
    obtain ⟨t, ht, et⟩ := shorten φ B ι act v a hpos hn
    have h := word_mirror φ B ι act v a
    rw [e, mirror_opposite] at h
    have ht' : word φ B ι t = g := et.trans (h.symm.trans hv)
    have le := Nat.find_min' ex ⟨t, rfl, ht'⟩
    rw [List.length_cons] at hl
    omega

end Liu1912.Cartan.Based
