module

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel

/-! Simple-reflection proof of the lattice argument in Jihao Liu, liuxiv:2612.0205v2,
Lemma 19.12. S indexes minuscule weights, I simple roots, X the weight lattice. -/

@[expose] public section

namespace Liu1912

open FreeAbelianGroup

variable {S I X : Type} [AddCommGroup X]

abbrev Words (S : Type) := FreeAbelianGroup S

def degree : Words S →+ ℤ := lift (fun _ => 1)

@[simp] theorem degree_of (x : S) : degree (of x) = 1 := lift_apply_of _ _

theorem on_letters {A : Type} [AddCommGroup A] (f g : Words S →+ A)
    (h : ∀ x, f (of x) = g (of x)) (m : Words S) : f m = g m := by
  induction m using FreeAbelianGroup.induction_on with
  | zero => simp
  | of x => exact h x
  | neg x ih => rw [map_neg, map_neg, ih]
  | add x y ih jh => rw [map_add, map_add, ih, jh]

theorem degree_map (w : S → S) (m : Words S) : degree (map w m) = degree m :=
  on_letters (degree.comp (map w)) degree (by intro x; simp) m

def Connected (s : I → S → S) (d : S → S) (a : S) : Prop :=
  ∀ x, Relation.EqvGen (fun x y => (∃ i, y = s i x) ∨ y = d x) x a

/-- The simple coroot indexed by i is the weight difference of the chosen edge
at base i. Independence means that these coroots freely generate their span. -/
structure Data (S I X : Type) [AddCommGroup X] where
  wt : S → X
  s : I → S → S
  base : I → S
  d : S → S
  a : S
  connected : Connected s d a
  intertwine : ∀ i, ∃ j, ∀ x, d (s i x) = s j (d x)
  independent : Function.Injective (lift (fun i => wt (base i) - wt (s i (base i))))
  pairing : ∀ i x, ∃ z : ℤ, wt x - wt (s i x) = z • (wt (base i) - wt (s i (base i)))

namespace Data

variable (D : Data S I X)

def value : Words S →+ X := lift D.wt
def root : Words I →+ X := lift (fun i => D.wt (D.base i) - D.wt (D.s i (D.base i)))
def edge : Words I →+ Words S := lift (fun i => of (D.base i) - of (D.s i (D.base i)))
def rot : Words S →+ Words S := map D.d

@[simp] theorem value_of (x : S) : D.value (of x) = D.wt x := lift_apply_of _ _
@[simp] theorem rot_of (x : S) : D.rot (of x) = of (D.d x) := map_of_apply _
@[simp] theorem edge_of (i : I) :
    D.edge (of i) = of (D.base i) - of (D.s i (D.base i)) := lift_apply_of _ _
@[simp] theorem value_edge (c : Words I) : D.value (D.edge c) = D.root c :=
  on_letters (D.value.comp D.edge) D.root (by intro i; simp [root]) c
@[simp] theorem degree_edge (c : Words I) : degree (D.edge c) = 0 :=
  on_letters (degree.comp D.edge) 0 (by intro i; simp) c
@[simp] theorem degree_rot (m : Words S) : degree (D.rot m) = degree m := degree_map D.d m

def relPrime (moves reflections : Set (S → S)) : AddSubgroup (Words S) :=
  AddSubgroup.closure {m |
    (∃ w ∈ moves, ∃ r, D.value r = 0 ∧ m = map w r - r) ∨
    (D.value m = 0 ∧ ∃ s ∈ reflections, ∃ t, m = t - map s t)}

def rel : AddSubgroup (Words S) := D.value.ker

structure Actions (moves reflections : Set (S → S)) : Prop where
  diagram : D.d ∈ moves
  simple : ∀ i, D.s i ∈ reflections
  preserve : ∀ w ∈ moves, ∀ r, D.value r = 0 → D.value (map w r) = 0

def auxiliary (M T : Set (S → S)) : AddSubgroup (Words S) :=
  D.edge.range ⊔ D.relPrime M T

def q (M T : Set (S → S)) := QuotientAddGroup.mk' (D.auxiliary M T)

variable {D} {M T : Set (S → S)} (H : D.Actions M T)

theorem q_zero (m : Words S) : D.q M T m = 0 ↔ m ∈ D.auxiliary M T :=
  QuotientAddGroup.eq_zero_iff m

theorem q_prime {m : Words S} (hm : m ∈ D.relPrime M T) : D.q M T m = 0 :=
  (q_zero _).mpr ((show D.relPrime M T ≤ D.auxiliary M T from le_sup_right) hm)

@[simp] theorem q_edge (c : Words I) : D.q M T (D.edge c) = 0 :=
  (q_zero _).mpr ((show D.edge.range ≤ D.auxiliary M T from le_sup_left) ⟨c, rfl⟩)

include H

theorem upper : D.relPrime M T ≤ D.rel ⊓ degree.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro m (⟨w, hw, r, hr, rfl⟩ | ⟨hm, s, _, t, rfl⟩)
  · constructor
    · change D.value (map w r - r) = 0
      rw [map_sub, H.preserve w hw r hr, hr, sub_self]
    · change degree (map w r - r) = 0
      rw [map_sub, degree_map, sub_self]
  · exact ⟨hm, by change degree (t - map s t) = 0; rw [map_sub, degree_map, sub_self]⟩

theorem descend {m : Words S} (hm : D.value m = 0) (hq : D.q M T m = 0) :
    m ∈ D.relPrime M T := by
  obtain ⟨_, ⟨c, rfl⟩, r, hr, rfl⟩ := AddSubgroup.mem_sup.mp ((q_zero _).mp hq)
  have hz : D.value r = 0 := ((upper H) hr).1
  rw [map_add, hz, add_zero, value_edge] at hm
  have hc : c = 0 := D.independent (hm.trans (map_zero D.root).symm)
  simpa [hc] using hr

theorem simple_eq (i : I) (x : S) :
    D.q M T (of x) = D.q M T (of (D.s i x)) := by
  obtain ⟨z, hz⟩ := D.pairing i x
  let t := of x - z • of (D.base i)
  have ht : t - map (D.s i) t ∈ D.relPrime M T := by
    apply AddSubgroup.subset_closure
    refine Or.inr ⟨?_, D.s i, H.simple i, t, rfl⟩
    simp only [t, map_sub, map_zsmul, map_of_apply, value_of]
    rw [zsmul_sub] at hz
    rw [sub_sub_sub_comm, hz, sub_self]
  have e : t - map (D.s i) t = (of x - of (D.s i x)) - z • D.edge (of i) := by
    simp only [t, map_sub, map_zsmul, map_of_apply, edge_of, zsmul_sub]
    abel
  have h := q_prime ht
  rw [e, map_sub, map_sub, map_zsmul, q_edge, smul_zero, sub_zero] at h
  exact sub_eq_zero.mp h

theorem rot_eq {m : Words S} (hm : D.value m = 0) :
    D.q M T (D.rot m) = D.q M T m := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply q_prime
  exact AddSubgroup.subset_closure (Or.inl ⟨D.d, H.diagram, m, hm, rfl⟩)

theorem rot_simple (i : I) (x : S) :
    D.q M T (of (D.d x)) = D.q M T (of (D.d (D.s i x))) := by
  obtain ⟨j, hj⟩ := D.intertwine i
  rw [hj, simple_eq H j]

theorem rot_edge (c : Words I) : D.q M T (D.rot (D.edge c)) = 0 := by
  refine on_letters (((D.q M T).comp D.rot).comp D.edge) 0 ?_ c
  intro i
  simp only [AddMonoidHom.comp_apply, edge_of, map_sub, rot_of, AddMonoidHom.zero_apply]
  exact sub_eq_zero.mpr (rot_simple H i _)

omit H in
theorem invariant_zero {A : Type} [AddCommGroup A] (f : Words S →+ A)
    (hs : ∀ i x, f (of x) = f (of (D.s i x))) (hd : ∀ x, f (of x) = f (of (D.d x)))
    {m : Words S} (hm : degree m = 0) : f m = 0 := by
  have const (x : S) : f (of x) = f (of D.a) := by
    generalize ha : D.a = y
    have h := D.connected x
    rw [ha] at h
    clear ha
    induction h with
    | rel x y h =>
      rcases h with ⟨i, rfl⟩ | rfl
      · exact hs i x
      · exact hd x
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have formula (v : Words S) : f v = degree v • f (of D.a) := by
    induction v using FreeAbelianGroup.induction_on with
    | zero => simp
    | of x => simp [const x]
    | neg x ih => rw [map_neg, map_neg, neg_smul, ih]
    | add x y ih jh => rw [map_add, map_add, add_smul, ih, jh]
  rw [formula, hm, zero_smul]

theorem exponent_zero (k : ℤ) (hk : ∀ x, k • D.wt x ∈ D.root.range)
    {m : Words S} (hm : degree m = 0) : k • D.q M T m = 0 := by
  refine invariant_zero (D := D) (k • D.q M T) ?_ ?_ hm
  · intro i x
    change k • D.q M T (of x) = k • D.q M T (of (D.s i x))
    rw [simple_eq H i x]
  · intro x
    obtain ⟨c, hc⟩ := hk x
    have h := rot_eq H (m := k • of x - D.edge c) (by simp [hc])
    simp only [map_sub, map_zsmul, rot_of, rot_edge H, q_edge, sub_zero] at h
    exact h.symm

omit H in
theorem degree_lift {m : Words S} (h : D.value m ∈ D.root.range) :
    ∃ r ∈ D.rel, degree r = degree m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨m - D.edge c, ?_, by simp⟩
  change D.value (m - D.edge c) = 0
  simp [hc]

omit H in
theorem all_degrees {r : Words S} (hr : r ∈ D.rel) (hd : degree r = 1) :
    ∀ n : ℤ, ∃ m ∈ D.rel, degree m = n := by
  intro n
  exact ⟨n • r, D.rel.zsmul_mem hr n, by simp [hd]⟩

/-- Lemma 19.12 with the order-two diagram automorphism and exponent-three
weight quotient. No assumption about the relations of degree zero is made. -/
theorem e6 (period : ∀ x, D.d (D.d x) = x)
    (exp : ∀ x, (3 : ℤ) • D.wt x ∈ D.root.range)
    (orbit : D.wt D.a + D.wt (D.d D.a) ∈ D.root.range) :
    D.relPrime M T = D.rel ⊓ degree.ker ∧
      ∀ n : ℤ, ∃ m ∈ D.rel, degree m = n := by
  constructor
  · refine le_antisymm (upper H) ?_
    intro m hm
    have hv : D.value m = 0 := hm.1
    have hd : degree m = 0 := hm.2
    apply descend H hv
    have h2 := invariant_zero (D := D) (D.q M T + (D.q M T).comp D.rot)
      (by
        intro i x
        change D.q M T (of x) + D.q M T (D.rot (of x)) =
          D.q M T (of (D.s i x)) + D.q M T (D.rot (of (D.s i x)))
        rw [rot_of, rot_of, simple_eq H i x, rot_simple H i x])
      (by
        intro x
        simp [period, add_comm]) hd
    change D.q M T m + D.q M T (D.rot m) = 0 at h2
    rw [rot_eq H hv] at h2
    have h3 := exponent_zero H 3 exp hd
    rw [show (3 : ℤ) = 1 + 1 + 1 from rfl, add_smul, add_smul, one_smul, h2, zero_add] at h3
    exact h3
  · obtain ⟨r, hr, er⟩ := degree_lift (D := D) (m := (3 : ℤ) • of D.a)
      (by rw [map_zsmul, value_of]; exact exp _)
    obtain ⟨t, ht, et⟩ := degree_lift (D := D) (m := of D.a + of (D.d D.a))
      (by simpa using orbit)
    apply all_degrees (D.rel.sub_mem hr ht)
    rw [map_sub, er, et, map_zsmul, map_add, degree_of, degree_of]
    rfl

/-- The order-three generator is available for both cyclic and full triality.
No transposition of D4 is needed. -/
theorem d4 (period : ∀ x, D.d (D.d (D.d x)) = x)
    (exp : ∀ x, (2 : ℤ) • D.wt x ∈ D.root.range)
    (orbit : D.wt D.a + D.wt (D.d D.a) + D.wt (D.d (D.d D.a)) ∈ D.root.range) :
    D.relPrime M T = D.rel ⊓ degree.ker ∧
      ∀ n : ℤ, ∃ m ∈ D.rel, degree m = n := by
  constructor
  · refine le_antisymm (upper H) ?_
    intro m hm
    have hv : D.value m = 0 := hm.1
    have hd : degree m = 0 := hm.2
    apply descend H hv
    have h3 := invariant_zero (D := D)
      (D.q M T + (D.q M T).comp D.rot + (D.q M T).comp (D.rot.comp D.rot))
      (by
        intro i x
        obtain ⟨j, hj⟩ := D.intertwine i
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, rot_of]
        rw [simple_eq H i x, rot_simple H i x, hj, rot_simple H j (D.d x)])
      (by
        intro x
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, rot_of, period]
        abel) hd
    change D.q M T m + D.q M T (D.rot m) + D.q M T (D.rot (D.rot m)) = 0 at h3
    have hv' : D.value (D.rot m) = 0 := H.preserve D.d H.diagram m hv
    rw [rot_eq H hv', rot_eq H hv] at h3
    have h2 := exponent_zero H 2 exp hd
    rw [show (2 : ℤ) = 1 + 1 from rfl, add_smul, one_smul] at h2
    rwa [h2, zero_add] at h3
  · obtain ⟨r, hr, er⟩ := degree_lift (D := D) (m := (2 : ℤ) • of D.a)
      (by rw [map_zsmul, value_of]; exact exp _)
    obtain ⟨t, ht, et⟩ := degree_lift (D := D) (m := of D.a + of (D.d D.a) + of (D.d (D.d D.a)))
      (by simpa using orbit)
    apply all_degrees (D.rel.sub_mem ht hr)
    rw [map_sub, et, er, map_zsmul, map_add, map_add, degree_of, degree_of, degree_of]
    rfl

end Data
end Liu1912
