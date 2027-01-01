module

public import CurveMinRoots

/-! The table already includes every nonzero minuscule coweight.
A missing weight maximizing the sum of its positive-root values would be
dominant. A single root bound then contradicts the checked binary test. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    [P.IsCrystallographic] (c : Numbered B ι T)

include c in
theorem word_bound (y : Xmin P) (x : Fin r → ℤ)
    (hy : ∀ i, P.root' (ι i).val y.val = (x i : ℂ))
    (w : List (Fin r)) (a : Fin r) : w.foldl T.move x a ≤ 1 := by
  induction w generalizing x y with
  | nil =>
    have h := y.property.2 (ι a).val
    rw [hy] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have e : x a = -1 ∨ x a = 0 ∨ x a = 1 := by exact_mod_cast h
    simp only [List.foldl_nil]
    omega
  | cons i w ih =>
    apply ih (RootPairing.Equiv.reflection P (ι i).val • y)
    intro j
    rw [reflect_val]
    exact step_eval c hy i j

variable [P.IsRootSystem] [Fintype R] [P.IsReduced] (h : T.Checked)

theorem dominant (y : Xmin P) (hy : ∀ i, 0 ≤ (P.root' (ι i).val y.val).re) :
    y ∈ Set.range (letter c h) := by
  have binary (i : Fin r) : ∃ b : Bool, P.root' (ι i).val y.val =
      ((if b then 1 else 0 : ℤ) : ℂ) := by
    have hi := y.property.2 (ι i).val
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with e | e | e
    · have he := hy i
      norm_num [e] at he
    · exact ⟨false, by simp [e]⟩
    · exact ⟨true, by simp [e]⟩
  choose u hu using binary
  have eq (i : Fin r) : P.root' (ι i).val y.val = (Table.binary u i : ℂ) := hu i
  have nonzero : ∃ i, u i = true := by
    by_contra! hn
    apply y.property.1
    apply simple_ext B ι
    intro i
    simp only [eq, Table.binary, hn, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, map_zero]
  obtain ⟨w, a, test⟩ := h.top
  obtain ⟨t, ht⟩ := test u nonzero (word_bound c y _ eq w a)
  refine ⟨t, Subtype.ext (simple_ext B ι ?_)⟩
  intro i
  change P.root' (ι i).val (weight B ι T t) = _
  rw [simple_value, ht, eq]

theorem letter_surjective : Surjective (letter c h) := by
  classical
  have := finite B ι
  let _ := Fintype.ofFinite (Xmin P)
  let missing := Finset.univ.filter (fun y => y ∉ Set.range (letter c h))
  let score (y : Xmin P) := ∑ a ∈ positives B, (P.root' a y.val).re
  intro z
  by_contra hn
  have hz : z ∈ missing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  obtain ⟨y, hy, hm⟩ := Finset.exists_max_image missing score ⟨z, hz⟩
  have hy' := (Finset.mem_filter.mp hy).2
  apply hy'
  apply dominant c h
  intro i
  let a := (ι i).val
  let s := RootPairing.Equiv.reflection P a
  have hs : s • y ∈ missing := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨t, ht⟩
    apply hy'
    refine ⟨T.s i t, ?_⟩
    apply Subtype.ext
    change weight B ι T (T.s i t) = y.val
    have he : weight B ι T t = P.coreflection a y.val :=
      (congrArg Subtype.val ht).trans (reflect_val a y)
    rw [← reflect_weight c h, he]
    exact P.coreflection_same a _
  let v (b : R) := (P.root' b y.val).re
  have step := hm _ hs
  have score_eq : score (s • y) = ∑ b ∈ positives B, v (P.reflectionPerm a b) := by
    simp only [score, v, s, reflect_val, reflect_eval]
  have inv : v (P.reflectionPerm a a) = -v a := by
    unfold v
    rw [opposite (coordinates (P := P) y.val) a, Complex.neg_re]
  rw [score_eq, reflected_sum B v (ι i).property inv] at step
  change 0 ≤ v a
  change (∑ b ∈ positives B, v b) - 2 * v a ≤ ∑ b ∈ positives B, v b at step
  linarith only [step]

def labels : Fin n ≃ Xmin P :=
  Equiv.ofBijective (letter c h) ⟨letter_injective c h, letter_surjective c h⟩

end Liu1912.Cartan.Based.Xmin
