module

public import Ramification
public import Mathlib.SetTheory.Cardinal.Finite

/-! Check the transitivity and the reflection counts used in Lemma 19.4(3)
on the minuscule tables. The comparison with the given geometric action
requires the indicated generators. -/

@[expose] public section
namespace Liu1912.Table
open MulAction

variable {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k)

theorem transitive (G : Type) [Group G] [MulAction G (Fin n)]
    (hs : ∀ i, ∃ g : G, ∀ j, g • j = T.s i j)
    (hd : ∃ g : G, ∀ j, g • j = T.d j) : IsPretransitive G (Fin n) := by
  have down (x : Fin n) : ∃ g : G, g • x = 0 := by
    induction x using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
    | h x ih =>
      by_cases h : x = 0
      · exact ⟨1, (one_smul G x).trans h⟩
      rcases T.descent x h with hlt | ⟨i, hlt⟩
      · obtain ⟨g, hg⟩ := hd
        obtain ⟨a, ha⟩ := ih (T.d x) hlt
        exact ⟨a * g, by rw [mul_smul, hg, ha]⟩
      · obtain ⟨g, hg⟩ := hs i
        obtain ⟨a, ha⟩ := ih (T.s i x) hlt
        exact ⟨a * g, by rw [mul_smul, hg, ha]⟩
  constructor
  intro x y
  obtain ⟨g, hg⟩ := down x
  obtain ⟨p, hp⟩ := down y
  exact ⟨p⁻¹ * g, by rw [mul_smul, hg, ← hp, inv_smul_smul]⟩

theorem fixed_count (hl : T.LocalData) {m : ℕ}
    (hc : ∀ i, (Finset.univ.filter fun j => T.s i j = j).card = m)
    {s : Fin n → Fin n} (h : T.Reflection s) :
    Nat.card {j : Fin n // s j = j} = m := by
  induction h with
  | simple i =>
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hc i
  | @conj i w _ ih =>
    refine (Nat.card_congr (α := {j : Fin n // (T.s i ∘ w ∘ T.s i) j = j})
      (β := {j : Fin n // w j = j}) ?_).trans ih
    refine ⟨fun j => ⟨T.s i j, ?_⟩, fun j => ⟨T.s i j, ?_⟩,
      fun j => Subtype.ext (hl.invol i j), fun j => Subtype.ext (hl.invol i j)⟩
    · have e := congrArg (T.s i) j.property
      simpa only [Function.comp_apply, hl.invol] using e
    · simp only [Function.comp_apply, hl.invol, j.property]

theorem fixed_D4 {s : Fin 24 → Fin 24} (h : D4.table.Reflection s) :
    Nat.card {j : Fin 24 // s j = j} = 12 :=
  D4.table.fixed_count D4.localData (by decide +kernel) h

theorem fixed_E6 {s : Fin 54 → Fin 54} (h : E6.table.Reflection s) :
    Nat.card {j : Fin 54 // s j = j} = 30 :=
  E6.table.fixed_count E6.localData (by decide +kernel) h


/-- The support counts each orbit once. A point with two labels contributes
one to the discrepancy between degree and size of the support. -/
theorem count_support {J P : Type} [Finite J] (f : J → P) (s : J → J) (a : P → Prop)
    (hf : Function.Surjective f) (he : ∀ i j, f i = f j ↔ i = j ∨ i = s j)
    (ha : ∀ j, a (f j) ↔ s j = j) :
    Nat.card {z // a z} = Nat.card {j // s j = j} ∧
    Nat.card J = Nat.card P + Nat.card {z // ¬a z} ∧
    Nat.card P = Nat.card {z // a z} + Nat.card {z // ¬a z} := by
  classical
  let g : {j // s j = j} → {z // a z} := fun j => ⟨f j, (ha j).mpr j.property⟩
  have hb : Function.Bijective g := by
    constructor
    · intro i j h
      have e := (he i j).mp (congrArg Subtype.val h)
      exact Subtype.ext (e.elim id fun h' => h'.trans j.property)
    · rintro ⟨z, hz⟩
      obtain ⟨j, rfl⟩ := hf z
      exact ⟨⟨j, (ha _).mp hz⟩, rfl⟩
  refine ⟨(Nat.card_congr (Equiv.ofBijective g hb)).symm, ?_⟩
  let _ := Fintype.ofFinite J
  have := Finite.of_surjective f hf
  let _ := Fintype.ofFinite P
  have hc (z : P) :
      (Finset.univ.filter fun i => f i = z).card = 1 + if ¬a z then 1 else 0 := by
    obtain ⟨j, rfl⟩ := hf z
    have eq : (Finset.univ.filter fun i => f i = f j) = {j, s j} := by
      ext i
      simpa using he i j
    rw [eq, ha]
    by_cases h : s j = j
    · simp [h]
    · rw [Finset.card_pair (Ne.symm h), ite_eq_left h]
  simp only [Nat.card_eq_fintype_card]
  constructor
  · have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Finset.sum_boole, Nat.cast_id] at h
    rwa [Fintype.card_subtype (fun z => ¬a z)]
  · rw [Fintype.card_subtype_compl]
    exact (Nat.add_sub_of_le (Fintype.card_le_of_injective _ (Subtype.val_injective (p := a)))).symm


end Liu1912.Table
