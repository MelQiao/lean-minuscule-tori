module

public import CurveWeights

/-! Integer checks needed for matching the abstract minuscule coweights.
The test first moves to the closed dominant chamber, where all simple
values lie in {0,1}. One more root suffices to bound the candidates. -/

@[expose] public section
namespace Liu1912.Table

variable {n r : ℕ} [NeZero n] {k : ℤ} (T : Table n r k)

def entry (j i : Fin r) : ℤ := row (T.adj j) j (axis 1 i)

def move (x : Fin r → ℤ) (i j : Fin r) : ℤ := x j - x i * T.entry j i

def binary (u : Fin r → Bool) (i : Fin r) : ℤ := if u i then 1 else 0

structure Checked : Prop where
  separate : ∀ x y, (∀ i, T.label x i = T.label y i) → x = y
  simple : ∀ i t j, T.label (T.s i t) j = T.move (T.label t) i j
  outer : ∀ t i, T.label (T.d t) (T.perm i) = T.label t i
  top : ∃ (w : List (Fin r)) (a : Fin r), ∀ u : Fin r → Bool, (∃ i, u i = true) →
    w.foldl T.move (binary u) a ≤ 1 → ∃ t, ∀ i, T.label t i = binary u i

theorem checked_D4 : D4.table.Checked where
  separate := by decide +kernel
  simple := by decide +kernel
  outer := by decide +kernel
  top := ⟨[1,3,2,1], 0, by decide +kernel⟩

theorem checked_E6 : E6.table.Checked where
  separate := by decide +kernel
  simple := by decide +kernel
  outer := by decide +kernel
  top := ⟨[1,3,4,5,2,3,4,1,3,2], 0, by decide +kernel⟩

theorem swap_D4 :
    ∀ t i, D4.table.label (D4.swap t) (#v[0, 1, 3, 2].get i) = D4.table.label t i := by
  decide +kernel

end Liu1912.Table
