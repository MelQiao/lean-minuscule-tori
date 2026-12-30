module

public import Solution
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi

/-! Concrete scaled simple-coroot coordinates. A weight is encoded by k times
its coordinates, with k = 3 in E6 and k = 2 in D4. Scaling is injective. -/

@[expose] public section
namespace Liu1912

open FreeAbelianGroup

variable {r n : ℕ} [NeZero n]

def axis (k : ℤ) (i j : Fin r) : ℤ := if j = i then k else 0

theorem axis_coeff (k : ℤ) (v : Words (Fin r)) (i : Fin r) :
    lift (axis k) v i = k * toFinsupp v i := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    simp only [lift_apply_of, axis, toFinsupp_of, Finsupp.single_apply]
    by_cases h : i = x <;> simp [h, Ne.symm]
  | neg x ih => simp only [map_neg, Pi.neg_apply, Finsupp.neg_apply, ih, Int.mul_neg]
  | add x y ih jh => simp [ih, jh, Int.mul_add]

theorem axis_independent {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (lift (axis (r := r) k)) := by
  intro x y h
  apply (equivFinsupp _).injective
  ext i
  change toFinsupp x i = toFinsupp y i
  apply (Int.mul_eq_mul_left_iff hk).mp
  rw [← axis_coeff, ← axis_coeff, h]

theorem axis_range (k : ℤ) (v : Fin r → ℤ) : k • v ∈ (lift (axis k)).range := by
  refine ⟨Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm v), ?_⟩
  funext i
  rw [axis_coeff, toFinsupp_toFreeAbelianGroup, Pi.smul_apply, zsmul_eq_mul]
  simp

theorem connected_of_descent (s : Fin r → Fin n → Fin n) (d : Fin n → Fin n)
    (h : ∀ x, x ≠ 0 → d x < x ∨ ∃ i, s i x < x) : Connected s d 0 := by
  intro x
  induction x using WellFounded.induction (measure (fun i : Fin n => i.val)).wf with
  | h x ih =>
    by_cases hx : x = 0
    · subst x; exact .refl _
    rcases h x hx with hd | ⟨i, hi⟩
    · exact .trans _ _ _ (.rel _ _ (.inr rfl)) (ih _ hd)
    · exact .trans _ _ _ (.rel _ _ (.inl ⟨i, rfl⟩)) (ih _ hi)

def neighbours (l : List (Fin r)) : (Fin r → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun v => (l.map v).sum) (by
    intro a b
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]; abel)

def row (l : List (Fin r)) (i : Fin r) : (Fin r → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun v => 2 * v i - neighbours l v) (by
    intro a b
    simp only [Pi.add_apply, Int.mul_add, map_add]
    abel)

/-- The table is checked by proof terms, including the action on coordinates. -/
structure Table (n r : ℕ) [NeZero n] (k : ℤ) where
  wt : Fin n → Fin r → ℤ
  s : Fin r → Fin n → Fin n
  base : Fin r → Fin n
  d : Fin n → Fin n
  perm : Fin r → Fin r
  label : Fin n → Fin r → ℤ
  adj : Fin r → List (Fin r)
  cartan : ∀ i x, label x i * k = row (adj i) i (wt x)
  nonzero : k ≠ 0
  descent : ∀ x, x ≠ 0 → d x < x ∨ ∃ i, s i x < x
  conjugate : ∀ i x, d (s i x) = s (perm i) (d x)
  diagram : ∀ x i, wt (d x) (perm i) = wt x i
  onto : ∀ j, ∃ i, perm i = j
  basis : ∀ i j, wt (base i) j - wt (s i (base i)) j = axis k i j
  step : ∀ i x j, wt x j - wt (s i x) j = label x i * axis k i j
  bounds : ∀ x i, -1 ≤ label x i ∧ label x i ≤ 1
  nontrivial : ∀ x, ∃ i, label x i ≠ 0
  distinct : ∀ x y, (∀ i, wt x i = wt y i) → x = y

namespace Table

variable {k : ℤ} (B : Table n r k)

theorem roots : (fun i => B.wt (B.base i) - B.wt (B.s i (B.base i))) = axis k :=
  funext fun i => funext (B.basis i)

def data : Data (Fin n) (Fin r) (Fin r → ℤ) where
  wt := B.wt
  s := B.s
  base := B.base
  d := B.d
  a := 0
  connected := connected_of_descent _ _ B.descent
  intertwine i := ⟨B.perm i, B.conjugate i⟩
  independent := by rw [B.roots]; exact axis_independent B.nonzero
  pairing i x := by
    refine ⟨B.label x i, ?_⟩
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, B.basis, B.step, Int.cast_id]

theorem scaled (v : Fin r → ℤ) : k • v ∈ B.data.root.range := by
  change k • v ∈ (lift (fun i => B.wt (B.base i) - B.wt (B.s i (B.base i)))).range
  rw [B.roots]
  exact axis_range k v


/-- Permutations of coordinates send zero weight to zero. -/
theorem diagram_preserves (w : Fin n → Fin n) (p : Fin r → Fin r)
    (hp : ∀ j, ∃ i, p i = j) (hw : ∀ x i, B.wt (w x) (p i) = B.wt x i)
    (m : Words (Fin n)) (hm : B.data.value m = 0) : B.data.value (map w m) = 0 := by
  have e (i : Fin r) (v : Words (Fin n)) : B.data.value (map w v) (p i) = B.data.value v i := by
    induction v using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x => rw [map_of_apply, Data.value_of, Data.value_of]; exact hw x i
    | neg x ih => simp only [map_neg, Pi.neg_apply, ih]
    | add x y ih jh => simp only [map_add, Pi.add_apply, ih, jh]
  funext j
  obtain ⟨i, rfl⟩ := hp j
  rw [e, hm]
  rfl

/-- Generate the image of W ⋊ Δ by composition. The last generator is either
the identity or the extra outer transposition in full triality. -/
inductive Move (extra : Fin n → Fin n) : (Fin n → Fin n) → Prop
  | one : Move extra id
  | simple (i) : Move extra (B.s i)
  | diagram : Move extra B.d
  | other : Move extra extra
  | mul {u v} : Move extra u → Move extra v → Move extra (u ∘ v)

/-- All Weyl conjugates of the simple reflections. -/
inductive Reflection : (Fin n → Fin n) → Prop
  | simple (i) : Reflection (B.s i)
  | conj (i) {w} : Reflection w → Reflection (B.s i ∘ w ∘ B.s i)

theorem simple_preserves (i : Fin r) (m : Words (Fin n)) (hm : B.data.value m = 0) :
    B.data.value (map (B.s i) m) = 0 := by
  have e (v : Words (Fin n)) (j : Fin r) :
      B.data.value v j - B.data.value (map (B.s i) v) j =
        if j = i then row (B.adj i) i (B.data.value v) else 0 := by
    induction v using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x =>
      rw [map_of_apply, Data.value_of, Data.value_of]
      change B.wt x j - B.wt (B.s i x) j = _
      rw [B.step]
      by_cases h : j = i
      · subst j
        simp only [axis, ↓reduceIte]
        exact B.cartan i x
      · simp [axis, h]
    | neg x ih =>
      rw [map_neg, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, map_neg, ← neg_sub', ih]
      split <;> simp
    | add x y ih jh =>
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
        add_sub_add_comm, ih, jh]
      split <;> simp
  funext j
  have h := e m j
  simpa [hm] using h

theorem actions (extra : Fin n → Fin n)
    (he : ∀ m, B.data.value m = 0 → B.data.value (map extra m) = 0) :
    B.data.Actions {w | B.Move extra w} {s | B.Reflection s} where
  diagram := Move.diagram
  simple := Reflection.simple
  preserve := by
    intro w hw
    change B.Move extra w at hw
    induction hw with
    | one =>
      intro m hm
      rw [on_letters (map id) (AddMonoidHom.id _) (by intro x; simp) m]
      exact hm
    | simple i => exact B.simple_preserves i
    | diagram => exact B.diagram_preserves _ _ B.onto B.diagram
    | other => exact he
    | @mul u v _ _ hu hv =>
      intro m hm
      rw [on_letters (map (u ∘ v)) ((map u).comp (map v)) (by intro x; simp) m]
      exact hu _ (hv m hm)

theorem cyclic_actions : B.data.Actions {w | B.Move id w} {s | B.Reflection s} := by
  apply B.actions
  intro m hm
  rw [on_letters (map id) (AddMonoidHom.id _) (by intro x; simp) m]
  exact hm

end Table

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

namespace D4

def weights : Fin 24 → Fin 4 → ℤ :=
  #v[
    #v[2, 2, 1, 1].get,
    #v[1, 2, 1, 2].get,
    #v[0, 2, 1, 1].get,
    #v[1, 2, 2, 1].get,
    #v[1, 2, 1, 0].get,
    #v[0, 0, 1, 1].get,
    #v[1, 2, 0, 1].get,
    #v[1, 0, 1, 0].get,
    #v[0, 0, -1, 1].get,
    #v[0, 0, 1, -1].get,
    #v[1, 0, 0, 1].get,
    #v[-1, 0, 1, 0].get,
    #v[1, 0, -1, 0].get,
    #v[0, 0, -1, -1].get,
    #v[-1, 0, 0, 1].get,
    #v[1, 0, 0, -1].get,
    #v[-1, 0, -1, 0].get,
    #v[0, -2, -1, -1].get,
    #v[-1, 0, 0, -1].get,
    #v[-1, -2, -1, 0].get,
    #v[-2, -2, -1, -1].get,
    #v[-1, -2, 0, -1].get,
    #v[-1, -2, -1, -2].get,
    #v[-1, -2, -2, -1].get].get

def reflections : Fin 4 → Fin 24 → Fin 24 :=
  #v[
    #v[2, 1, 0, 3, 4, 5, 6, 11, 8, 9, 14, 7, 16, 13, 10, 18, 12, 20, 15, 19, 17, 21, 22, 23].get,
    #v[0, 1, 5, 3, 7, 2, 10, 4, 8, 9, 6, 11, 12, 17, 14, 15, 19, 13, 21, 16, 20, 18, 22, 23].get,
    #v[0, 1, 2, 6, 4, 8, 3, 12, 5, 13, 10, 16, 7, 9, 14, 15, 11, 17, 18, 19, 20, 23, 22, 21].get,
    #v[0, 4, 2, 3, 1, 9, 6, 7, 13, 5, 15, 11, 12, 8, 18, 10, 16, 17, 14, 22, 20, 21, 19, 23].get].get

def cycle : Fin 24 → Fin 24 :=
  #v[3, 0, 6, 1, 2, 10, 4, 5, 15, 14, 7, 8, 9, 18, 12, 11, 13, 21, 16, 17, 23, 19, 20, 22].get

def pairing (x : Fin 24) : Fin 4 → ℤ :=
  let w := weights x
  #v[(2 * w 0 - w 1) / 2, (2 * w 1 - w 0 - w 2 - w 3) / 2, (2 * w 2 - w 1) / 2, (2 * w 3 - w 1) / 2].get

def table : Table 24 4 2 where
  wt := weights
  s := reflections
  base := #v[0, 2, 3, 1].get
  d := cycle
  perm := #v[2, 1, 3, 0].get
  label := pairing
  adj := #v[[1], [0, 2, 3], [1], [1]].get
  cartan := by decide +kernel
  nonzero := by decide
  descent := by decide +kernel
  conjugate := by decide +kernel
  diagram := by decide +kernel
  onto := by decide +kernel
  basis := by decide +kernel
  step := by decide +kernel
  bounds := by decide +kernel
  nontrivial := by decide +kernel
  distinct := by decide +kernel

def swap : Fin 24 → Fin 24 := #v[0, 3, 2, 1, 6, 5, 4, 10, 9, 8, 7, 14, 15, 13, 11, 12, 18, 17, 16, 21, 20, 19, 23, 22].get
-- The orbit sum divided by 2 is #v[2, 3, 2, 2].get
end D4

namespace E6

def weights : Fin 54 → Fin 6 → ℤ :=
  #v[
    #v[4, 3, 5, 6, 4, 2].get,
    #v[2, 3, 4, 6, 5, 4].get,
    #v[1, 3, 5, 6, 4, 2].get,
    #v[2, 3, 4, 6, 5, 1].get,
    #v[1, 3, 2, 6, 4, 2].get,
    #v[2, 3, 4, 6, 2, 1].get,
    #v[1, 3, 2, 3, 4, 2].get,
    #v[2, 3, 4, 3, 2, 1].get,
    #v[1, 0, 2, 3, 4, 2].get,
    #v[1, 3, 2, 3, 1, 2].get,
    #v[2, 0, 4, 3, 2, 1].get,
    #v[2, 3, 1, 3, 2, 1].get,
    #v[1, 0, 2, 3, 1, 2].get,
    #v[1, 3, 2, 3, 1, -1].get,
    #v[2, 0, 1, 3, 2, 1].get,
    #v[-1, 3, 1, 3, 2, 1].get,
    #v[1, 0, 2, 0, 1, 2].get,
    #v[1, 0, 2, 3, 1, -1].get,
    #v[-1, 0, 1, 3, 2, 1].get,
    #v[2, 0, 1, 0, 2, 1].get,
    #v[1, 0, -1, 0, 1, 2].get,
    #v[1, 0, 2, 0, 1, -1].get,
    #v[-1, 0, 1, 0, 2, 1].get,
    #v[2, 0, 1, 0, -1, 1].get,
    #v[-2, 0, -1, 0, 1, 2].get,
    #v[1, 0, -1, 0, 1, -1].get,
    #v[1, 0, 2, 0, -2, -1].get,
    #v[-1, 0, -2, 0, 2, 1].get,
    #v[-1, 0, 1, 0, -1, 1].get,
    #v[2, 0, 1, 0, -1, -2].get,
    #v[-2, 0, -1, 0, 1, -1].get,
    #v[1, 0, -1, 0, -2, -1].get,
    #v[-1, 0, -2, 0, -1, 1].get,
    #v[-1, 0, 1, 0, -1, -2].get,
    #v[-2, 0, -1, 0, -2, -1].get,
    #v[1, 0, -1, -3, -2, -1].get,
    #v[-1, 0, -2, -3, -1, 1].get,
    #v[-1, 0, -2, 0, -1, -2].get,
    #v[-2, 0, -1, -3, -2, -1].get,
    #v[1, -3, -1, -3, -2, -1].get,
    #v[-1, -3, -2, -3, -1, 1].get,
    #v[-1, 0, -2, -3, -1, -2].get,
    #v[-2, -3, -1, -3, -2, -1].get,
    #v[-2, 0, -4, -3, -2, -1].get,
    #v[-1, -3, -2, -3, -1, -2].get,
    #v[-1, 0, -2, -3, -4, -2].get,
    #v[-2, -3, -4, -3, -2, -1].get,
    #v[-1, -3, -2, -3, -4, -2].get,
    #v[-2, -3, -4, -6, -2, -1].get,
    #v[-1, -3, -2, -6, -4, -2].get,
    #v[-2, -3, -4, -6, -5, -1].get,
    #v[-1, -3, -5, -6, -4, -2].get,
    #v[-2, -3, -4, -6, -5, -4].get,
    #v[-4, -3, -5, -6, -4, -2].get].get

def reflections : Fin 6 → Fin 54 → Fin 54 :=
  #v[
    #v[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 15, 12, 13, 18, 11, 16, 17, 14, 22, 24, 21, 19, 28, 20, 30, 26, 27, 23, 33, 25, 34, 32, 29, 31, 38, 36, 37, 35, 42, 40, 41, 39, 43, 44, 45, 46, 47, 48, 49, 50, 53, 52, 51].get,
    #v[0, 1, 2, 3, 4, 5, 8, 10, 6, 12, 7, 14, 9, 17, 11, 18, 16, 13, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40, 37, 42, 35, 36, 44, 38, 46, 41, 47, 43, 45, 48, 49, 50, 51, 52, 53].get,
    #v[0, 1, 4, 3, 2, 5, 6, 11, 8, 9, 14, 7, 12, 13, 10, 15, 20, 17, 18, 19, 16, 25, 27, 23, 24, 21, 31, 22, 32, 29, 30, 26, 28, 37, 34, 35, 36, 33, 43, 39, 40, 41, 46, 38, 44, 45, 42, 47, 48, 51, 50, 49, 52, 53].get,
    #v[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 16, 13, 19, 15, 12, 21, 22, 14, 20, 17, 18, 23, 24, 25, 26, 27, 28, 29, 30, 35, 36, 33, 38, 31, 32, 41, 34, 39, 40, 37, 42, 43, 44, 45, 48, 49, 46, 47, 50, 51, 52, 53].get,
    #v[0, 1, 2, 5, 4, 3, 9, 7, 12, 6, 10, 11, 8, 13, 14, 15, 16, 17, 18, 23, 20, 26, 28, 19, 24, 31, 21, 32, 22, 29, 34, 25, 27, 33, 30, 35, 36, 37, 38, 39, 40, 45, 42, 43, 47, 41, 46, 44, 50, 49, 48, 51, 52, 53].get,
    #v[0, 3, 2, 1, 4, 5, 6, 7, 8, 13, 10, 11, 17, 9, 14, 15, 21, 12, 18, 19, 25, 16, 22, 29, 30, 20, 26, 27, 33, 23, 24, 31, 37, 28, 34, 35, 41, 32, 38, 39, 44, 36, 42, 43, 40, 45, 46, 47, 48, 49, 52, 51, 50, 53].get].get

def cycle : Fin 54 → Fin 54 :=
  #v[1, 0, 3, 2, 5, 4, 7, 6, 10, 11, 8, 9, 14, 15, 12, 13, 19, 18, 17, 16, 23, 22, 21, 20, 29, 28, 27, 26, 25, 24, 33, 32, 31, 30, 37, 36, 35, 34, 41, 40, 39, 38, 44, 45, 42, 43, 47, 46, 49, 48, 51, 50, 53, 52].get

def pairing (x : Fin 54) : Fin 6 → ℤ :=
  let w := weights x
  #v[(2 * w 0 - w 2) / 3, (2 * w 1 - w 3) / 3, (2 * w 2 - w 0 - w 3) / 3, (2 * w 3 - w 1 - w 2 - w 4) / 3, (2 * w 4 - w 3 - w 5) / 3, (2 * w 5 - w 4) / 3].get

def table : Table 54 6 3 where
  wt := weights
  s := reflections
  base := #v[0, 6, 2, 4, 3, 1].get
  d := cycle
  perm := #v[5, 1, 4, 3, 2, 0].get
  label := pairing
  adj := #v[[2], [3], [0, 3], [1, 2, 4], [3, 5], [4]].get
  cartan := by decide +kernel
  nonzero := by decide
  descent := by decide +kernel
  conjugate := by decide +kernel
  diagram := by decide +kernel
  onto := by decide +kernel
  basis := by decide +kernel
  step := by decide +kernel
  bounds := by decide +kernel
  nontrivial := by decide +kernel
  distinct := by decide +kernel

-- The orbit sum divided by 3 is #v[2, 2, 3, 4, 3, 2].get
end E6

/-- The original kernel and surjectivity statements for one concrete diagram. -/
def Table.conclusion {k : ℤ} (B : Table n r k) (extra : Fin n → Fin n) : Prop :=
  B.data.relPrime {w | B.Move extra w} {s | B.Reflection s} = B.data.rel ⊓ degree.ker ∧
    ∀ z : ℤ, ∃ m ∈ B.data.rel, degree m = z

namespace D4

theorem triality (extra : Fin 24 → Fin 24)
    (he : ∀ m, table.data.value m = 0 → table.data.value (map extra m) = 0) :
    table.conclusion extra := by
  apply Data.d4 (table.actions extra he)
  · exact (show ∀ x, cycle (cycle (cycle x)) = x by decide +kernel)
  · exact fun x => table.scaled (weights x)
  · have h : weights 0 + weights (cycle 0) + weights (cycle (cycle 0)) =
        (2 : ℤ) • (#v[2, 3, 2, 2].get : Fin 4 → ℤ) := by
      funext j
      revert j
      decide +kernel
    change weights 0 + weights (cycle 0) + weights (cycle (cycle 0)) ∈ table.data.root.range
    rw [h]
    exact table.scaled _

theorem cyclic : table.conclusion id := by
  apply triality
  intro m hm
  rw [on_letters (map id) (AddMonoidHom.id _) (by intro x; simp) m]
  exact hm

theorem symmetric : table.conclusion swap := by
  apply triality
  exact table.diagram_preserves swap (#v[0, 1, 3, 2].get : Fin 4 → Fin 4)
    (by decide +kernel) (by decide +kernel)

end D4

theorem E6.cyclic : E6.table.conclusion id := by
  apply Data.e6 E6.table.cyclic_actions
  · exact (show ∀ x, E6.cycle (E6.cycle x) = x by decide +kernel)
  · exact fun x => E6.table.scaled (E6.weights x)
  · have h : E6.weights 0 + E6.weights (E6.cycle 0) =
        (3 : ℤ) • (#v[2, 2, 3, 4, 3, 2].get : Fin 6 → ℤ) := by
      funext j
      revert j
      decide +kernel
    change E6.weights 0 + E6.weights (E6.cycle 0) ∈ E6.table.data.root.range
    rw [h]
    exact E6.table.scaled _

end Liu1912
