module

public import Ramification
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic

/-! The quadratic splitting coordinate u on the completed disc, t = u².
We use the full multiplicative group of nonzero complex Laurent series. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace Quadratic
open HahnSeries

abbrev L := LaurentSeries ℂ
abbrev U := Additive Lˣ

def twist (f : L) : L where
  coeff j := (-1 : ℂ) ^ j * f.coeff j
  isPWO_support' := by
    apply f.isPWO_support.mono
    intro j hj
    rw [mem_support]
    exact fun h => hj (by simp [h])

theorem twist_coeff (f : L) (j : ℤ) :
    (twist f).coeff j = (-1 : ℂ) ^ j * f.coeff j := rfl

theorem support_twist (f : L) : (twist f).support = f.support := by
  ext j
  simp [mem_support, twist_coeff, zpow_ne_zero _ (show (-1 : ℂ) ≠ 0 by simp)]

theorem twist_mul (f g : L) : twist (f * g) = twist f * twist g := by
  apply HahnSeries.ext
  funext j
  rw [twist_coeff, coeff_mul, Finset.mul_sum, coeff_mul]
  refine Finset.sum_congr ?_ ?_
  · ext ij
    simp only [Finset.mem_antidiagonal, support_twist]
  · intro ij hij
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    rw [twist_coeff, twist_coeff, ← he, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      mul_mul_mul_comm]

theorem twist_twice (f : L) : twist (twist f) = f := by
  apply HahnSeries.ext
  funext j
  rw [twist_coeff, twist_coeff, ← mul_assoc, ← mul_zpow]
  simp

theorem twist_ne {f : L} (hf : f ≠ 0) : twist f ≠ 0 := by
  rw [← support_nonempty_iff, support_twist, support_nonempty_iff]
  exact hf

theorem order_twist {f : L} (hf : f ≠ 0) : (twist f).order = f.order := by
  have h (x : L) (hx : x ≠ 0) : (twist x).order ≤ x.order := by
    apply order_le_of_coeff_ne_zero
    rw [← mem_support, support_twist, mem_support]
    exact mt coeff_order_eq_zero.mp hx
  exact le_antisymm (h f hf) (by simpa [twist_twice] using h (twist f) (twist_ne hf))

def sigma : U →+ U :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (Units.mk0 (twist a.toMul.val)
    (twist_ne a.toMul.ne_zero))) (by
      intro a b
      exact Additive.ext (Units.ext (twist_mul a.toMul.val b.toMul.val)))

def ord : U →+ ℤ :=
  AddMonoidHom.mk' (fun a => a.toMul.val.order)
    (fun a b => HahnSeries.order_mul a.toMul.ne_zero b.toMul.ne_zero)

def u : U := Additive.ofMul (Units.mk0 (single (1 : ℤ) (1 : ℂ)) (single_ne_zero one_ne_zero))

def disc : Disc U where
  sigma := sigma
  square a := Additive.ext (Units.ext (twist_twice a.toMul.val))
  ord := ord
  invariant a := order_twist a.toMul.ne_zero
  u := u
  uniformizer := order_single one_ne_zero

theorem sigma_u : (sigma u).toMul.val = -u.toMul.val := by
  change twist (single (1 : ℤ) (1 : ℂ)) = -single (1 : ℤ) (1 : ℂ)
  apply HahnSeries.ext
  funext j
  rw [twist_coeff, coeff_neg, coeff_single]
  split <;> simp_all

theorem norm_u : (u + sigma u).toMul.val = -(u.toMul.val ^ 2) := by
  change u.toMul.val * (sigma u).toMul.val = _
  rw [sigma_u]
  generalize u.toMul.val = a
  rw [pow_two]
  exact mul_neg a a

/-- In the fixed field the splitting order is even. In particular the norm
of u has the smallest possible positive order there. -/
theorem even_fixed (a : U) (ha : sigma a = a) : Even (ord a) := by
  let f := a.toMul.val
  have h : twist f = f := congrArg (fun z : U => z.toMul.val) ha
  change Even f.order
  by_contra hn
  have he := congrArg (fun g : L => g.coeff f.order) h
  change (twist f).coeff f.order = f.coeff f.order at he
  rw [twist_coeff, (Int.not_even_iff_odd.mp hn).neg_one_zpow, neg_one_mul] at he
  exact a.toMul.ne_zero (coeff_order_eq_zero.mp (neg_eq_self.mp he))

theorem norm_minimal : sigma (u + sigma u) = u + sigma u ∧ ord (u + sigma u) = 2 ∧
    ∀ a : U, sigma a = a → 0 < ord a → 2 ≤ ord a := by
  change disc.sigma (disc.u + disc.sigma disc.u) = disc.u + disc.sigma disc.u ∧
    disc.ord (disc.u + disc.sigma disc.u) = 2 ∧ _
  refine ⟨by rw [map_add, disc.square _]; exact add_comm (disc.sigma disc.u) disc.u,
    by rw [map_add, disc.invariant, disc.uniformizer]; decide, ?_⟩
  intro a ha hpos
  obtain ⟨j, hj⟩ := even_fixed a ha
  omega

/-- Every equivariant tuple of nonzero Laurent series has a unique divisor.
This also proves agreement of its torus class with ψ on the full source. -/
theorem divisor {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k} (b : Branch B)
    (f : Fin n → U) (hf : ∀ j, f (b.s j) = sigma (f j)) :
    ∃! d : b.Div, (∀ j, ord (f j) = b.pullOrder d j) ∧
      b.reduce disc (b.product disc f hf) = b.psi disc d := by
  classical
  let coeff (j : Fin n) := if b.s j = j then ord (f j) / 2 else ord (f j)
  have hinv (j : Fin n) : coeff (b.s j) = coeff j := by
    have h : ord (f (b.s j)) = ord (f j) := by rw [hf]; exact disc.invariant _
    simp only [coeff, h, b.inv.injective.eq_iff]
  let c : b.Point → ℤ := Quotient.lift (s := b.orbit) coeff (by
    intro x y h
    change x = y ∨ x = b.s y at h
    rcases h with rfl | rfl
    · rfl
    · exact hinv y)
  let _ : Fintype b.Point := Fintype.ofSurjective b.proj (by
    intro y; induction y using Quotient.inductionOn with
    | _ x => exact ⟨x, rfl⟩)
  let d : b.Div := Finsupp.toFreeAbelianGroup (Finsupp.equivFunOnFinite.symm c)
  have hd (j) : ord (f j) = b.pullOrder d j := by
    rw [Branch.pullOrder]
    have hc : FreeAbelianGroup.toFinsupp d (b.proj j) = coeff j := by
      simp only [d, FreeAbelianGroup.toFinsupp_toFreeAbelianGroup]
      exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply c) (b.proj j)
    rw [hc]
    dsimp only [coeff]
    split
    next hj =>
      have ha := hf j
      rw [hj] at ha
      obtain ⟨z, hz⟩ := even_fixed (f j) ha.symm
      omega
    next => exact (one_mul _).symm
  refine ⟨d, ⟨hd, b.descent disc d f hf hd⟩, ?_⟩
  rintro e ⟨he, _⟩
  apply (FreeAbelianGroup.equivFinsupp _).injective
  ext y
  induction y using Quotient.inductionOn with
  | _ j =>
    change FreeAbelianGroup.toFinsupp e (b.proj j) = FreeAbelianGroup.toFinsupp d (b.proj j)
    have hh := (he j).symm.trans (hd j)
    simp only [Branch.pullOrder] at hh
    split at hh <;> omega

end Quadratic

theorem D4.ramified (s : Fin 24 → Fin 24) (hs : D4.table.Reflection s) :
    let b : Branch D4.table := ⟨D4.localData, s, hs⟩
    (b.psi Quadratic.disc).ker = D4.table.data.rel.map b.push :=
  Branch.kernel _ _

theorem E6.ramified (s : Fin 54 → Fin 54) (hs : E6.table.Reflection s) :
    let b : Branch E6.table := ⟨E6.localData, s, hs⟩
    (b.psi Quadratic.disc).ker = E6.table.data.rel.map b.push :=
  Branch.kernel _ _

end Liu1912
