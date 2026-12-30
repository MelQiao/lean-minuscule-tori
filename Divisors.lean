module

public import Instances

/-! Algebraic part of Proposition 19.13, Steps 2–4 (liuxiv:2612.0205v2).
The local input is the valuation test on p. 287. We derive the integral correction,
the local kernel formula and the degree-zero comparison, before passing to Picard classes. -/

@[expose] public section
namespace Liu1912

open FreeAbelianGroup

variable {r n : ℕ} [NeZero n] {k : ℤ} {B : Table n r k}
variable {A Q C : Type} [AddCommGroup A] [AddCommGroup Q]

namespace Table

structure LocalData (B : Table n r k) : Prop where
  invol : ∀ i x, B.s i (B.s i x) = x
  neighbour : ∀ i, ∃ j, row (B.adj j) j (axis k i) = -k

def coord (B : Table n r k) (i : Fin r) : Words (Fin n) →+ ℤ :=
  lift (fun x => B.label x i)

theorem coord_row (i : Fin r) (m : Words (Fin n)) :
    row (B.adj i) i (B.data.value m) = B.coord i m * k := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    rw [Data.value_of, coord, lift_apply_of]
    exact (B.cartan i x).symm
  | neg x ih => rw [map_neg, map_neg, map_neg, ih, Int.neg_mul]
  | add x y ih jh => rw [map_add, map_add, map_add, ih, jh, Int.add_mul]

theorem reflect_diff (i : Fin r) (m : Words (Fin n)) :
    B.data.value m - B.data.value (map (B.s i) m) = B.coord i m • axis k i := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x =>
    rw [map_of_apply, Data.value_of, Data.value_of, coord, lift_apply_of]
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    exact B.step i x j
  | neg x ih => rw [map_neg, map_neg, map_neg, map_neg, ← neg_sub', ih, neg_smul]
  | add x y ih jh =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm, ih, jh, add_smul]

/-- The neighbouring row forces divisibility by two on an anti-invariant weight. -/
theorem anti (H : B.LocalData) (i : Fin r) (m : Words (Fin n))
    (h : B.data.value m + B.data.value (map (B.s i) m) = 0) :
    ∃ z : ℤ, B.data.value m = z • axis k i := by
  obtain ⟨j, hj⟩ := H.neighbour i
  have e := reflect_diff (B := B) i m
  rw [eq_neg_of_add_eq_zero_right h, sub_neg_eq_add] at e
  have f := congrArg (row (B.adj j) j) e
  rw [map_add, map_zsmul, hj, coord_row, zsmul_eq_mul, Int.cast_id, Int.mul_neg,
    ← Int.add_mul, ← Int.neg_mul, Int.mul_eq_mul_right_iff B.nonzero] at f
  have c : B.coord i m = -B.coord j m + -B.coord j m := by omega
  rw [c, add_smul] at e
  refine ⟨-B.coord j m, ?_⟩
  funext a
  have t := congrFun e a
  simp only [Pi.add_apply] at t
  omega

/-- Integral correction for a point fixed by any root reflection. -/
theorem correct (H : B.LocalData) (s : Fin n → Fin n) (hs : B.Reflection s)
    (f : Words (Fin n) →+ A) (fixed : ∀ m, f (map s m) = f m)
    (m : Words (Fin n)) (antiInv : B.data.value m + B.data.value (map s m) = 0) :
    ∃ t ∈ B.data.rel, f t = f m := by
  induction hs generalizing m f with
  | simple i =>
    obtain ⟨z, hz⟩ := anti H i m antiInv
    let l := B.data.edge (of i)
    have hval : B.data.value l = axis k i := by
      dsimp only [l]
      rw [Data.value_edge]
      change lift (fun j => B.wt (B.base j) - B.wt (B.s j (B.base j))) (of i) = _
      rw [B.roots, lift_apply_of]
    have hf : f l = 0 := by
      have a := fixed (of (B.base i))
      rw [map_of_apply] at a
      simp only [l, Data.edge_of, map_sub]
      exact sub_eq_zero.mpr a.symm
    refine ⟨m - z • l, ?_, by simp [hf]⟩
    change B.data.value (m - z • l) = 0
    rw [map_sub, map_zsmul, hz, hval, sub_self]
  | @conj i w _ ih =>
    let u := map (B.s i)
    have inv (x : Words (Fin n)) : u (u x) = x :=
      on_letters (u.comp u) (AddMonoidHom.id _) (by intro y; simp [u, H.invol]) x
    have comp (x : Words (Fin n)) :
        map (B.s i ∘ w ∘ B.s i) x = u (map w (u x)) :=
      on_letters _ (u.comp ((map w).comp u)) (by intro y; simp [u]) x
    have hf (x) : (f.comp u) (map w x) = (f.comp u) x := by
      have hx := fixed (u x)
      rw [comp, inv] at hx
      exact hx
    rw [comp] at antiInv
    have h := B.simple_preserves i (m + u (map w (u m))) (by rw [map_add]; exact antiInv)
    change B.data.value (u (m + u (map w (u m)))) = 0 at h
    rw [map_add, inv, map_add] at h
    obtain ⟨t, ht, he⟩ := ih (f.comp u) hf (u m) h
    exact ⟨u t, B.simple_preserves i t ht, he.trans (congrArg f (inv m))⟩

end Table

/-- C indexes the points above the base curve, A is the divisor group,
Q the target of ψ. The fields are the geometric inputs on pp. 287–288.
Neither (19.12) nor the equality in Step 3 is a field. -/
structure Fibres (B : Table n r k) (extra : Fin n → Fin n)
    (C A Q : Type) [AddCommGroup A] [AddCommGroup Q] where
  atPoint : C → Words (Fin n) →+ A
  deg : A →+ ℤ
  psi : A →+ Q
  degree_at : ∀ c m, deg (atPoint c m) = degree m
  transport : ∀ w, B.Move extra w → ∀ b, ∃ c, ∀ m, atPoint b (map w m) = atPoint c m
  fixed : ∀ s, B.Reflection s → ∃ c, ∀ m, atPoint c (map s m) = atPoint c m
  test : ∀ c, (∀ m, psi (atPoint c m) = 0 ↔ B.data.value m = 0) ∨
    ∃ s, B.Reflection s ∧ (∀ m, atPoint c (map s m) = atPoint c m) ∧
      ∀ m, psi (atPoint c m) = 0 ↔ B.data.value m + B.data.value (map s m) = 0

namespace Fibres
variable {extra : Fin n → Fin n} (P : Fibres B extra C A Q)

def localSum : AddSubgroup A :=
  AddSubgroup.closure {a | ∃ c, a ∈ (P.atPoint c).range ⊓ P.psi.ker}

def differences : AddSubgroup A :=
  AddSubgroup.closure {a | ∃ c b m, m ∈ B.data.rel ∧ a = P.atPoint c m - P.atPoint b m}

theorem diff_mem (c b : C) (m : Words (Fin n)) (hm : m ∈ B.data.rel) :
    P.atPoint c m - P.atPoint b m ∈ P.differences :=
  AddSubgroup.subset_closure ⟨c, b, m, hm, rfl⟩

theorem reflection_preserves (s : Fin n → Fin n) (hs : B.Reflection s)
    (m : Words (Fin n)) (hm : B.data.value m = 0) : B.data.value (map s m) = 0 := by
  induction hs generalizing m with
  | simple i => exact B.simple_preserves i _ hm
  | @conj i w _ ih =>
    rw [on_letters (map (B.s i ∘ w ∘ B.s i))
      ((map (B.s i)).comp ((map w).comp (map (B.s i)))) (by intro x; simp) m]
    exact B.simple_preserves i _ (ih _ (B.simple_preserves i _ hm))

theorem rel_zero (c : C) {m : Words (Fin n)} (hm : m ∈ B.data.rel) :
    P.psi (P.atPoint c m) = 0 := by
  rcases P.test c with h | ⟨s, hs, _, h⟩
  · exact (h m).mpr hm
  · change B.data.value m = 0 at hm
    exact (h m).mpr (by rw [reflection_preserves s hs m hm, hm, add_zero])

/-- (19.12), taking the supported divisors at c to be the image of atPoint c. -/
theorem local_kernel (H : B.LocalData) (c : C) :
    (P.atPoint c).range ⊓ P.psi.ker = B.data.rel.map (P.atPoint c) := by
  apply le_antisymm
  · rintro _ ⟨⟨m, rfl⟩, hm⟩
    rcases P.test c with h | ⟨s, hs, hf, h⟩
    · exact ⟨m, (h m).mp hm, rfl⟩
    · exact Table.correct H s hs (P.atPoint c) hf m ((h m).mp hm)
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, P.rel_zero c hm⟩

theorem diff_le : P.differences ≤ P.localSum ⊓ P.deg.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro a ⟨c, b, m, hm, rfl⟩
  have mem (p : C) : P.atPoint p m ∈ P.localSum :=
    AddSubgroup.subset_closure ⟨p, ⟨m, rfl⟩, P.rel_zero p hm⟩
  refine ⟨P.localSum.sub_mem (mem c) (mem b), ?_⟩
  change P.deg (_ - _) = 0
  rw [map_sub, P.degree_at, P.degree_at, sub_self]

/-- Collapse a sum over arbitrary fibres to a single representative, modulo differences. -/
theorem collapse (H : B.LocalData) (c : C) {a : A} (ha : a ∈ P.localSum) :
    ∃ m ∈ B.data.rel, a - P.atPoint c m ∈ P.differences := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b, hb⟩ := hx
    rw [P.local_kernel H] at hb
    obtain ⟨m, hm, rfl⟩ := hb
    exact ⟨m, hm, P.diff_mem b c m hm⟩
  | zero => exact ⟨0, B.data.rel.zero_mem, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨m, hm, em⟩ := ih
    obtain ⟨t, ht, et⟩ := jh
    refine ⟨m + t, B.data.rel.add_mem hm ht, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact P.differences.add_mem em et
  | neg x _ ih =>
    obtain ⟨m, hm, em⟩ := ih
    refine ⟨-m, B.data.rel.neg_mem hm, ?_⟩
    rw [map_neg, ← neg_sub']
    exact P.differences.neg_mem em

/-- The two types of generators vanish in the quotient by moving-point differences.
For a reflection it is the difference, not its primitive, that must be a relation. -/
theorem kill_prime (c : C) :
    B.data.relPrime {w | B.Move extra w} {s | B.Reflection s} ≤
      P.differences.comap (P.atPoint c) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro a (⟨w, hw, m, hm, rfl⟩ | ⟨ha, s, hs, t, ht⟩)
  · obtain ⟨b, hb⟩ := P.transport w hw c
    change P.atPoint c (map w m - m) ∈ P.differences
    rw [map_sub, hb m]
    exact P.diff_mem b c m hm
  · obtain ⟨b, hb⟩ := P.fixed s hs
    have eq : P.atPoint b a = 0 := by rw [ht, map_sub, hb, sub_self]
    have h := P.diff_mem c b a ha
    rwa [eq, sub_zero] at h

/-- Step 3 already works in the divisor group, then passes to classes. -/
theorem compare (H : B.LocalData) (L : B.conclusion extra) (c : C) :
    P.localSum ⊓ P.deg.ker = P.differences := by
  refine le_antisymm ?_ P.diff_le
  rintro a ⟨ha, hd⟩
  obtain ⟨m, hm, he⟩ := P.collapse H c ha
  have hzero : P.deg (a - P.atPoint c m) = 0 := (P.diff_le he).2
  change P.deg a = 0 at hd
  rw [map_sub, hd, P.degree_at, zero_sub, neg_eq_zero] at hzero
  have ht : P.atPoint c m ∈ P.differences :=
    P.kill_prime c (by rw [L.1]; exact ⟨hm, hzero⟩)
  simpa using P.differences.add_mem he ht

theorem picard {Pic : Type} [AddCommGroup Pic] (cl : A →+ Pic)
    (H : B.LocalData) (L : B.conclusion extra) (c : C) :
    (P.localSum ⊓ P.deg.ker).map cl = P.differences.map cl := by
  rw [P.compare H L c]

/-- Start of Step 4. The correction can be supported over any prescribed point. -/
theorem adjust (L : B.conclusion extra) (c : C) (a : A) (z : ℤ) :
    ∃ m ∈ B.data.rel, P.psi (a + P.atPoint c m) = P.psi a ∧ P.deg (a + P.atPoint c m) = z := by
  obtain ⟨m, hm, he⟩ := L.2 (z - P.deg a)
  exact ⟨m, hm, by rw [map_add, P.rel_zero c hm, add_zero],
    by rw [map_add, P.degree_at, he, add_sub_cancel]⟩

def Result : Prop :=
  (∀ c, (P.atPoint c).range ⊓ P.psi.ker = B.data.rel.map (P.atPoint c)) ∧
  P.localSum ⊓ P.deg.ker = P.differences ∧
  ∀ c a z, ∃ m ∈ B.data.rel, P.psi (a + P.atPoint c m) = P.psi a ∧ P.deg (a + P.atPoint c m) = z

theorem assemble [NeZero r] (H : B.LocalData) (L : B.conclusion extra) : P.Result := by
  obtain ⟨c, _⟩ := P.fixed _ (Table.Reflection.simple (0 : Fin r))
  exact ⟨P.local_kernel H, P.compare H L c, P.adjust L⟩

end Fibres

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem D4.localData : D4.table.LocalData := by
  constructor <;> decide +kernel

theorem E6.localData : E6.table.LocalData := by
  constructor <;> decide +kernel

theorem D4.cyclic_divisors (P : Fibres D4.table id C A Q) : P.Result :=
  P.assemble D4.localData D4.cyclic

theorem D4.symmetric_divisors (P : Fibres D4.table D4.swap C A Q) : P.Result :=
  P.assemble D4.localData D4.symmetric

theorem E6.cyclic_divisors (P : Fibres E6.table id C A Q) : P.Result :=
  P.assemble E6.localData E6.cyclic

end Liu1912
