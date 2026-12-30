module

public import Laurent

/-! Integral frames permuted by inertia split the local map before taking orders. -/

@[expose] public section
namespace Liu1912
open FreeAbelianGroup Branch

variable {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k}

def evaluate (x : Fin n) : characters B →+ ℤ :=
  AddMonoidHom.mk' (fun χ => χ.val (of x)) (by intro _ _; rfl)

theorem char_ext {χ η : characters B} (h : ∀ x, evaluate x χ = evaluate x η) : χ = η :=
  Subtype.ext (AddMonoidHom.ext (on_letters χ.val η.val h))

theorem act_eval (b : Branch B) (χ : characters B) (x : Fin n) :
    evaluate x (b.act χ) = evaluate (b.s x) χ := by
  change χ.val (map b.s (of x)) = _
  rw [map_of_apply]; rfl

structure Frame (B : Table n r k) (s : Fin n → Fin n) where
  e : Fin r → Fin n
  d : Fin r → characters B
  t : Fin r → Fin r
  invol : Function.Involutive t
  perm : ∀ i, s (e i) = e (t i)
  dual : ∀ i j, evaluate (e j) (d i) = if i = j then 1 else 0
  separate : ∀ χ η : characters B, (∀ i, evaluate (e i) χ = evaluate (e i) η) → χ = η

namespace Frame
variable {s : Fin n → Fin n}

def conjugate (F : Frame B s) (b : Branch B) : Frame B (b.s ∘ s ∘ b.s) where
  e i := b.s (F.e i)
  d i := b.act (F.d i)
  t := F.t
  invol := F.invol
  perm i := by simp only [Function.comp_apply, b.inv _, F.perm]
  dual i j := by rw [act_eval, b.inv _, F.dual]
  separate χ η h := by
    have he : b.act χ = b.act η := F.separate _ _ (by
      intro i; rw [act_eval, act_eval]; exact h i)
    apply char_ext
    intro x
    have hx := congrArg (evaluate (b.s x)) he
    rwa [act_eval, act_eval, b.inv _] at hx

theorem expand (F : Frame B s) (χ : characters B) :
    ∑ i, evaluate (F.e i) χ • F.d i = χ := by
  apply F.separate
  intro j
  simp [map_sum, map_zsmul, F.dual]

theorem perm_dual (b : Branch B) (F : Frame B b.s) (i : Fin r) :
    b.act (F.d i) = F.d (F.t i) := by
  apply F.separate
  intro j
  rw [act_eval, F.perm, F.dual, F.dual]
  have h : i = F.t j ↔ F.t i = j := by
    constructor
    · rintro rfl; exact F.invol j
    · rintro rfl; exact (F.invol i).symm
  simp only [h]

def total : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | m+1, f => f 0 + total m (fun i => f i.succ)

theorem total_eq (m : ℕ) (f : Fin m → ℤ) : total m f = ∑ i, f i := by
  induction m with
  | zero => rw [total, Fin.sum_univ_zero]
  | succ m ih => rw [total, Fin.sum_univ_succ, ih]

def lin (B : Table n r k) (c : Fin r → ℤ) (x : Fin n) :=
  total r (fun j => c j * B.label x j)

def dualRow (B : Table n r k) (c : Fin r → ℤ) : characters B := by
  refine ⟨lift (lin B c), ?_⟩
  intro m hm
  have hc (j) : B.coord j m = 0 := by
    apply (Int.mul_eq_mul_right_iff B.nonzero).mp
    rw [← Table.coord_row, hm, map_zero, zero_mul]
  have e : lift (lin B c) m = ∑ j, c j * B.coord j m := by
    clear hc hm
    induction m using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x => simp only [lift_apply_of, lin, total_eq, Table.coord]
    | neg x ih => simp [ih]
    | add x y ih jh => simp [ih, jh, mul_add, Finset.sum_add_distrib]
  simp [e, hc]

theorem dual_eval (c : Fin r → ℤ) (x : Fin n) :
    evaluate x (dualRow B c) = lin B c x := lift_apply_of _ _

def certify (B : Table n r k) (s : Fin n → Fin n) (e : Fin r → Fin n)
    (p : Fin r → Fin r) (c : Fin r → Fin r → ℤ)
    (hi : ∀ i, p (p i) = i) (hp : ∀ i, s (e i) = e (p i))
    (hd : ∀ i j, lin B (c i) (e j) = if i = j then 1 else 0)
    (hw : ∀ x j, total r (fun i => lin B (c i) x * B.wt (e i) j) = B.wt x j) :
    Frame B s where
  e := e
  d i := dualRow B (c i)
  t := p
  invol := hi
  perm := hp
  dual i j := (dual_eval _ _).trans (hd i j)
  separate χ η h := by
    apply char_ext
    intro x
    let m : Words (Fin n) := ∑ i, lin B (c i) x • of (e i)
    have hm : B.data.value (m - of x) = 0 := by
      rw [map_sub, sub_eq_zero]
      funext j
      simp only [m, map_sum, map_zsmul, Data.value_of, Finset.sum_apply,
        zsmul_eq_mul]
      exact (total_eq _ _).symm.trans (hw x j)
    have v (a : characters B) : evaluate x a = ∑ i, lin B (c i) x * evaluate (e i) a := by
      have hh := a.property _ hm
      rw [map_sub, sub_eq_zero] at hh
      change a.val (of x) = _
      rw [← hh]
      simp only [m, map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]
      rfl
    rw [v χ, v η]
    simp only [h]

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def D4Letters : Fin 4 → Fin 4 → Fin 24 :=
  #v[#v[0, 2, 1, 3].get,
     #v[2, 5, 0, 1].get,
     #v[3, 6, 0, 1].get,
     #v[1, 4, 0, 3].get].get

def D4Rows : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  #v[#v[#v[1, 1, 0, 0].get, #v[0, 1, 0, 0].get, #v[0, 0, 0, 1].get, #v[0, 0, 1, 0].get].get,
     #v[#v[0, 1, 1, 0].get, #v[0, 0, 1, 0].get, #v[1, 1, 1, 0].get, #v[0, 0, -1, 1].get].get,
     #v[#v[0, 1, 1, 0].get, #v[0, 1, 0, 0].get, #v[1, 0, 0, 0].get, #v[0, 0, 0, 1].get].get,
     #v[#v[0, 1, 0, 1].get, #v[0, 1, 0, 0].get, #v[1, 0, 0, 0].get, #v[0, 0, 1, 0].get].get].get

def D4Swap : Fin 4 → Fin 4 := #v[1, 0, 2, 3].get

def D4Frame (i : Fin 4) : Frame D4.table (D4.table.s i) :=
  certify D4.table _ (D4Letters i) D4Swap (D4Rows i)
    (by decide +kernel)
    ((by decide +kernel : ∀ l j, D4.table.s l (D4Letters l j) =
      D4Letters l (D4Swap j)) i)
    ((by decide +kernel : ∀ l a j, lin D4.table (D4Rows l a) (D4Letters l j) =
      if a = j then 1 else 0) i)
    ((by decide +kernel : ∀ l x j, total 4 (fun a =>
      lin D4.table (D4Rows l a) x * D4.table.wt (D4Letters l a) j) =
      D4.table.wt x j) i)

def E6Letters : Fin 6 → Fin 6 → Fin 54 :=
  #v[#v[0, 2, 1, 3, 4, 6].get,
     #v[6, 8, 0, 1, 2, 3].get,
     #v[2, 4, 0, 1, 3, 6].get,
     #v[4, 6, 0, 1, 2, 3].get,
     #v[3, 5, 0, 1, 2, 7].get,
     #v[1, 3, 0, 2, 4, 6].get].get

def E6Rows : Fin 6 → Fin 6 → Fin 6 → ℤ :=
  #v[#v[#v[1, 1, 1, 1, 0, 0].get, #v[0, 1, 1, 1, 0, 0].get, #v[0, -1, 0, 0, 1, 1].get, #v[0, -1, 0, 0, 1, 0].get, #v[0, 1, 0, 1, 0, 0].get, #v[0, 1, 0, 0, 0, 0].get].get,
     #v[#v[0, 0, 0, -1, 0, 0].get, #v[0, -1, 0, -1, 0, 0].get, #v[1, 0, 1, 0, 0, 0].get, #v[0, 1, 0, 2, 1, 1].get, #v[0, 0, 1, 0, 0, 0].get, #v[0, 1, 0, 2, 1, 0].get].get,
     #v[#v[0, 1, 1, 1, 0, 0].get, #v[0, 1, 0, 1, 0, 0].get, #v[1, 1, 1, 1, 0, 0].get, #v[0, -1, 0, 0, 1, 1].get, #v[0, -1, 0, 0, 1, 0].get, #v[0, 1, 0, 0, 0, 0].get].get,
     #v[#v[0, 1, 0, 1, 0, 0].get, #v[0, 1, 0, 0, 0, 0].get, #v[1, 1, 1, 1, 0, 0].get, #v[0, -1, 0, 0, 1, 1].get, #v[0, 1, 1, 1, 0, 0].get, #v[0, -1, 0, 0, 1, 0].get].get,
     #v[#v[0, 1, 0, 1, 1, 0].get, #v[0, 1, 0, 1, 0, 0].get, #v[1, -1, 1, 0, 0, 0].get, #v[0, 1, 0, 1, 1, 1].get, #v[0, -1, 1, 0, 0, 0].get, #v[0, 1, 0, 0, 0, 0].get].get,
     #v[#v[0, -1, 0, 0, 1, 1].get, #v[0, -1, 0, 0, 1, 0].get, #v[1, 1, 1, 1, 0, 0].get, #v[0, 1, 1, 1, 0, 0].get, #v[0, 1, 0, 1, 0, 0].get, #v[0, 1, 0, 0, 0, 0].get].get].get

def E6Swap : Fin 6 → Fin 6 := #v[1, 0, 2, 3, 4, 5].get

def E6Frame (i : Fin 6) : Frame E6.table (E6.table.s i) :=
  certify E6.table _ (E6Letters i) E6Swap (E6Rows i)
    (by decide +kernel)
    ((by decide +kernel : ∀ l j, E6.table.s l (E6Letters l j) =
      E6Letters l (E6Swap j)) i)
    ((by decide +kernel : ∀ l a j, lin E6.table (E6Rows l a) (E6Letters l j) =
      if a = j then 1 else 0) i)
    ((by decide +kernel : ∀ l x j, total 6 (fun a =>
      lin E6.table (E6Rows l a) x * E6.table.wt (E6Letters l a) j) =
      E6.table.wt x j) i)

theorem all (b : Branch B) (simple : ∀ i, Frame B (B.s i)) : Nonempty (Frame B b.s) := by
  obtain ⟨H,s,hs⟩ := b
  change Nonempty (Frame B s)
  induction hs with
  | simple i => exact ⟨simple i⟩
  | conj i _ ih =>
    obtain ⟨F⟩ := ih
    exact ⟨F.conjugate ⟨H, B.s i, .simple i⟩⟩

end Frame
end Liu1912
