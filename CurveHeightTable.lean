module

public import CurveMinRoots
public import Mathlib.Data.List.GetD

/-! Counts of roots of every positive height for the numbered D₄ and E₆ bases.
Each row records a height and the pairings of the root with simple coroots.
The finite checks give both closure under reflections staying positive and
a construction of each row from simple roots. -/

@[expose] public section
namespace Liu1912.Cartan.Based.Principal

structure HeightTable (m r : ℕ) where
  height : Fin m → ℤ
  label : Fin m → Fin r → ℤ

namespace HeightTable

variable {n r m : ℕ} [NeZero n] {k : ℤ} (A : HeightTable m r) (T : Table n r k)

structure Checked : Prop where
  separate : ∀ t u, (∀ j, A.label t j = A.label u j) → t = u
  simple : ∀ i, ∃ t, A.height t = 1 ∧ ∀ j, A.label t j = T.entry i j
  closed : ∀ t i, 0 < A.height t - A.label t i → ∃ u,
    A.height u = A.height t - A.label t i ∧
      ∀ j, A.label u j = A.label t j - A.label t i * T.entry i j
  descent : ∀ u, (A.height u = 1 ∧ ∃ i, ∀ j, A.label u j = T.entry i j) ∨
    ∃ t, t < u ∧ ∃ i, A.height u = A.height t - A.label t i ∧
      ∀ j, A.label u j = A.label t j - A.label t i * T.entry i j

def count (j : ℕ) : ℕ := (Finset.univ.filter fun t => A.height t = (j : ℤ)).card

def rows_D4 : HeightTable 12 4 where
  height := #v[1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 5].get
  label := #v[
    #v[2, -1, 0, 0].get, #v[-1, 2, -1, -1].get,
    #v[0, -1, 2, 0].get, #v[0, -1, 0, 2].get,
    #v[1, 1, -1, -1].get, #v[-1, 1, 1, -1].get,
    #v[-1, 1, -1, 1].get, #v[1, 0, 1, -1].get,
    #v[1, 0, -1, 1].get, #v[-1, 0, 1, 1].get,
    #v[1, -1, 1, 1].get, #v[0, 1, 0, 0].get].get

theorem checked_D4 : rows_D4.Checked D4.table where
  separate := by decide +kernel
  simple := by decide +kernel
  closed := by decide +kernel
  descent := by decide +kernel

def rows_E6 : HeightTable 36 6 where
  height := #v[1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4,
    5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 9, 10, 11].get
  label := #v[
    #v[2, 0, -1, 0, 0, 0].get, #v[0, 2, 0, -1, 0, 0].get,
    #v[-1, 0, 2, -1, 0, 0].get, #v[0, -1, -1, 2, -1, 0].get,
    #v[0, 0, 0, -1, 2, -1].get, #v[0, 0, 0, 0, -1, 2].get,
    #v[1, 0, 1, -1, 0, 0].get, #v[0, 1, -1, 1, -1, 0].get,
    #v[-1, -1, 1, 1, -1, 0].get, #v[0, -1, -1, 1, 1, -1].get,
    #v[0, 0, 0, -1, 1, 1].get, #v[1, -1, 0, 1, -1, 0].get,
    #v[-1, 1, 1, 0, -1, 0].get, #v[0, 1, -1, 0, 1, -1].get,
    #v[-1, -1, 1, 0, 1, -1].get, #v[0, -1, -1, 1, 0, 1].get,
    #v[1, 1, 0, 0, -1, 0].get, #v[1, -1, 0, 0, 1, -1].get,
    #v[-1, 1, 1, -1, 1, -1].get, #v[0, 1, -1, 0, 0, 1].get,
    #v[-1, -1, 1, 0, 0, 1].get, #v[1, 1, 0, -1, 1, -1].get,
    #v[1, -1, 0, 0, 0, 1].get, #v[-1, 0, 0, 1, 0, -1].get,
    #v[-1, 1, 1, -1, 0, 1].get, #v[1, 0, -1, 1, 0, -1].get,
    #v[1, 1, 0, -1, 0, 1].get, #v[-1, 0, 0, 1, -1, 1].get,
    #v[0, 0, 1, 0, 0, -1].get, #v[1, 0, -1, 1, -1, 1].get,
    #v[-1, 0, 0, 0, 1, 0].get, #v[0, 0, 1, 0, -1, 1].get,
    #v[1, 0, -1, 0, 1, 0].get, #v[0, 0, 1, -1, 1, 0].get,
    #v[0, -1, 0, 1, 0, 0].get, #v[0, 1, 0, 0, 0, 0].get].get

theorem checked_E6 : rows_E6.Checked E6.table where
  separate := by decide +kernel
  simple := by decide +kernel
  closed := by decide +kernel
  descent := by decide +kernel

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsCrystallographic] {B : P.Base} {ι : Fin r ≃ B.support}
    {A T} (c : Xmin.Numbered B ι T) (h : A.Checked T)

def Matches (B : P.Base) (ι : Fin r ≃ B.support) (A : HeightTable m r)
    (a : R) (t : Fin m) : Prop :=
  B.height a = A.height t ∧ ∀ j, P.pairingIn ℤ a (ι j).val = A.label t j

theorem height_reflect (a : R) (i : Fin r) :
    B.height (P.reflectionPerm (ι i).val a) = B.height a - P.pairingIn ℤ a (ι i).val := by
  have e := RootPairing.reflection_apply_root' ℤ (P := P) (i := (ι i).val) (j := a)
  rw [← P.root_reflectionPerm, sub_eq_add_neg, ← neg_smul] at e
  rw [B.height_add_zsmul e, RootPairing.Base.height_one_of_mem_support (ι i).property,
    zsmul_eq_mul, mul_one, Int.cast_id, sub_eq_add_neg]

include c in
theorem simple_match {t : Fin m} {i : Fin r}
    (hh : A.height t = 1) (hx : ∀ j, A.label t j = T.entry i j) :
    Matches B ι A (ι i).val t :=
  ⟨(RootPairing.Base.height_one_of_mem_support (ι i).property).trans hh.symm,
    fun j => (c i j).trans (hx j).symm⟩

include c in
theorem reflect_match {a : R} {t u : Fin m} (ha : Matches B ι A a t) (i : Fin r)
    (hh : A.height u = A.height t - A.label t i)
    (hx : ∀ j, A.label u j = A.label t j - A.label t i * T.entry i j) :
    Matches B ι A (P.reflectionPerm (ι i).val a) u := by
  constructor
  · rw [height_reflect, ha.1, ha.2, hh]
  intro j
  have e : P.root (P.reflectionPerm (ι i).val a) =
      (1 : ℤ) • P.root a + (-P.pairingIn ℤ a (ι i).val) • P.root (ι i).val := by
    rw [P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ, one_smul,
      neg_smul, sub_eq_add_neg]
  rw [RootPairing.pairingIn_eq_add_of_root_eq_smul_add_smul e, one_smul,
    smul_eq_mul, neg_mul, ha.2, ha.2, c, hx, sub_eq_add_neg]

include c h in
theorem realize (t : Fin m) : ∃ a, Matches B ι A a t := by
  induction t using WellFounded.induction (measure (fun u : Fin m => u.val)).wf with
  | h t ih =>
    rcases h.descent t with ⟨ht, i, hi⟩ | ⟨u, hu, i, ht, hi⟩
    · exact ⟨_, simple_match c ht hi⟩
    obtain ⟨a, ha⟩ := ih u hu
    exact ⟨_, reflect_match c ha i ht hi⟩

theorem unique_root [P.IsRootSystem] {a b : R} {t : Fin m}
    (ha : Matches B ι A a t) (hb : Matches B ι A b t) : a = b := by
  apply P.root.injective
  apply P.toPerfPair.injective
  apply B.toCoweightBasis.ext
  intro s
  obtain ⟨i, rfl⟩ := ι.surjective s
  rw [B.toCoweightBasis_apply]
  change P.pairing a (ι i).val = P.pairing b (ι i).val
  rw [← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ, ha.2, hb.2]

variable [Finite R] [P.IsReduced]

include c h in
theorem cover (a : R) (ha : B.IsPos a) : ∃ t, Matches B ι A a t := by
  induction a using WellFounded.induction (measure (fun a => (B.height a).toNat)).wf with
  | h a ih =>
    obtain ⟨b, hb, hab⟩ := ha.exists_mem_support_pos_pairingIn
    obtain ⟨i, hi⟩ := ι.surjective ⟨b, hb⟩
    have he : (ι i).val = b := congrArg Subtype.val hi
    rw [← he, P.zero_lt_pairingIn_iff'] at hab
    by_cases hsimple : a = (ι i).val
    · subst a
      obtain ⟨t, ht, hx⟩ := h.simple i
      exact ⟨t, simple_match c ht hx⟩
    have hp := ha.reflectionPerm (ι i).property hsimple
    have hs : B.height (P.reflectionPerm (ι i).val a) < B.height a := by
      rw [height_reflect]
      omega
    obtain ⟨t, ht⟩ := ih (P.reflectionPerm (ι i).val a) (by
      change (B.height _).toNat < (B.height _).toNat
      rw [B.isPos_iff] at hp
      omega) hp
    have htpos : 0 < A.height t - A.label t i := by
      rw [← ht.1, ← ht.2, ← height_reflect, P.reflectionPerm_self]
      exact ha
    obtain ⟨u, hu, hx⟩ := h.closed t i htpos
    exact ⟨u, by simpa only [P.reflectionPerm_self] using reflect_match c ht i hu hx⟩

include c h in
theorem card [P.IsRootSystem] (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} = A.count j := by
  choose root hr using realize c h
  let f : {t : Fin m // A.height t = (j : ℤ)} → {a : R // B.height a = (j : ℤ)} :=
    fun t => ⟨root t.val, (hr t.val).1.trans t.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t u e
      have he : root t.val = root u.val := congrArg Subtype.val e
      apply Subtype.ext
      apply h.separate
      intro i
      rw [← (hr t.val).2, ← (hr u.val).2, he]
    · rintro ⟨a, ha⟩
      have hp : B.IsPos a := by rw [B.isPos_iff, ha]; exact_mod_cast hj
      obtain ⟨t, ht⟩ := cover c h a hp
      exact ⟨⟨t, ht.1.symm.trans ha⟩, Subtype.ext (unique_root (hr t) ht)⟩
  refine (Nat.card_congr (Equiv.ofBijective f hf).symm).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem distribution (v : List ℕ) (bound : ∀ t, A.height t < (v.length : ℤ))
    (data : ∀ j : Fin v.length, A.count j.val = v.getD j.val 0) (j : ℕ) :
    A.count j = v.getD j 0 := by
  by_cases hj : j < v.length
  · exact data ⟨j, hj⟩
  rw [List.getD_eq_default _ _ (le_of_not_gt hj), count, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro t ht
  have he := (Finset.mem_filter.mp ht).2
  have hb := bound t
  omega

end HeightTable

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [Finite R] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] {B : P.Base}

theorem height_card_D4 {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} = [0, 4, 3, 3, 1, 1].getD j 0 := by
  rw [HeightTable.card c HeightTable.checked_D4 j hj]
  exact HeightTable.distribution _ (by decide +kernel) (by decide +kernel) j

theorem height_card_E6 {ι : Fin 6 ≃ B.support} (c : Xmin.Numbered B ι E6.table)
    (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} =
      [0, 6, 5, 5, 5, 4, 3, 3, 2, 1, 1, 1].getD j 0 := by
  rw [HeightTable.card c HeightTable.checked_E6 j hj]
  exact HeightTable.distribution _ (by decide +kernel) (by decide +kernel) j

theorem height_drop_D4 {ι : Fin 4 ≃ B.support} (c : Xmin.Numbered B ι D4.table)
    (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} =
      Nat.card {a : R // B.height a = ((j + 1 : ℕ) : ℤ)} +
        (if j = 3 then 2 else if j = 1 ∨ j = 5 then 1 else 0) := by
  rw [height_card_D4 c j hj, height_card_D4 c (j + 1) (by omega)]
  by_cases h : j < 6
  · lift j to Fin 6 using h
    revert j
    decide +kernel
  rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  split_ifs <;> omega

theorem height_drop_E6 {ι : Fin 6 ≃ B.support} (c : Xmin.Numbered B ι E6.table)
    (j : ℕ) (hj : 0 < j) :
    Nat.card {a : R // B.height a = (j : ℤ)} =
      Nat.card {a : R // B.height a = ((j + 1 : ℕ) : ℤ)} +
        (if j ∈ ({1, 4, 5, 7, 8, 11} : Finset ℕ) then 1 else 0) := by
  rw [height_card_E6 c j hj, height_card_E6 c (j + 1) (by omega)]
  by_cases h : j < 12
  · lift j to Fin 12 using h
    revert j
    decide +kernel
  rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  rw [ite_eq_right (by simp; omega)]

end Liu1912.Cartan.Based.Principal
