module

public import LocalPoints
public import Unramified
public import Mathlib.Algebra.Group.Pi.Units

/-! Liu v3, pp. 384–385. Determine field images and indices from inertia. -/

@[expose] public section
noncomputable section
namespace Liu1912
namespace LocalFactors
open Quadratic

variable {F : Type} [Field F] [Algebra K F] (i : F →ₐ[K] L)

theorem contains_fixed (x : L) (h : twist x = x) : ∃ a, i a = x := by
  let k : K := ⟨x, (fixed_iff x).mp h⟩
  exact ⟨algebraMap K F k, i.commutes k⟩

theorem fixed_image (h : ∀ a, twist (i a) = i a) :
    i.toRingHom.fieldRange = baseChange.fieldRange := by
  apply SetLike.ext
  intro x
  rw [RingHom.mem_fieldRange, RingHom.mem_fieldRange, ← fixed_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact h a
  · exact contains_fixed i x

theorem moved_image (h : ∃ a, twist (i a) ≠ i a) : Function.Surjective i := by
  obtain ⟨a, ha⟩ := h
  intro x
  let σ := twistEquiv
  have sq (z : L) : σ (σ z) = z := twist_twice z
  have hn : i a - σ (i a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  let d := (x - σ x) / (i a - σ (i a))
  have hd : σ d = d := by
    dsimp only [d]
    rw [map_div₀, map_sub, map_sub, sq, sq, ← neg_sub x, ← neg_sub (i a)]
    have negdiv {T : Type} [Field T] (a b : T) : -a / -b = a / b := neg_div_neg_eq a b
    exact negdiv (T := L) (x - σ x) (i a - σ (i a))
  have he : σ (x - d * i a) = x - d * i a := by
    rw [map_sub, map_mul, hd]
    have H : d * (i a - σ (i a)) = x - σ x := div_mul_cancel₀ _ hn
    rw [mul_sub] at H
    calc
      _ = x - (d * i a - d * σ (i a)) - d * σ (i a) := by rw [H]; abel
      _ = _ := by abel
  obtain ⟨p, hp⟩ := contains_fixed i d hd
  obtain ⟨q, hq⟩ := contains_fixed i _ he
  exact ⟨q + p * a, by rw [map_add, map_mul, hp, hq, sub_add_cancel]⟩

structure Order (F : Type) [Field F] where
  val : Additive Fˣ →+ ℤ
  parameter : ∃ a, val a = 1

variable {H : Type} [AddCommGroup H]

theorem scales (v w : H →+ ℤ) (hv : ∃ a, v a = 1)
    (reg : ∀ a, 0 ≤ v a → 0 ≤ w a) :
    ∃ e : ℤ, 0 ≤ e ∧ ∀ a, w a = e * v a := by
  obtain ⟨p, hp⟩ := hv
  refine ⟨w p, reg p (by rw [hp]; decide), fun a => ?_⟩
  have he : v (a - v a • p) = 0 := by rw [map_sub, map_zsmul, hp]; simp
  have l := reg _ he.ge
  have r := reg (-(a - v a • p)) (by rw [map_neg, he, neg_zero])
  rw [map_neg] at r
  have hz : w (a - v a • p) = 0 := by omega
  rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, sub_eq_zero] at hz
  exact hz.trans (mul_comm _ _)

def pull : Additive Fˣ →+ U := MonoidHom.toAdditive (Units.map i.toRingHom.toMonoidHom)

theorem hits (x : U) (h : ∃ a, i a = x.toMul.val) : ∃ a, pull i a = x := by
  obtain ⟨a, ha⟩ := h
  have hn : a ≠ 0 := fun e => x.toMul.ne_zero (by rw [← ha, e, map_zero])
  exact ⟨Additive.ofMul (Units.mk0 a hn), Additive.ext (Units.ext ha)⟩

variable (v : Order F)

def Regular : Prop := ∀ a, 0 ≤ v.val a → 0 ≤ ord (pull i a)

theorem fixed_order (h : ∀ a, twist (i a) = i a) (reg : Regular i v) (a : Additive Fˣ) :
    ord (pull i a) = 2 * v.val a := by
  obtain ⟨e, he, hscale⟩ := scales v.val (ord.comp (pull i)) v.parameter reg
  change ∀ z, ord (pull i z) = e * v.val z at hscale
  obtain ⟨p, hp⟩ := v.parameter
  have heven := even_fixed (pull i p) (Additive.ext (Units.ext (h p.toMul.val)))
  rw [hscale, hp, mul_one] at heven
  obtain ⟨z, hz⟩ := heven
  obtain ⟨t, ht⟩ := hits i (u + sigma u) (contains_fixed i _ (congrArg (fun w : U => w.toMul.val)
    norm_minimal.1))
  have h2 := hscale t
  rw [ht, norm_minimal.2.1] at h2
  have hd : z ∣ 1 := by
    refine ⟨v.val t, ?_⟩
    rw [hz, add_mul] at h2
    omega
  have := Int.eq_one_of_dvd_one (by omega) hd
  rw [hscale, show e = 2 by omega]

theorem moved_order (h : ∃ a, twist (i a) ≠ i a) (reg : Regular i v) (a : Additive Fˣ) :
    ord (pull i a) = v.val a := by
  obtain ⟨e, he, hscale⟩ := scales v.val (ord.comp (pull i)) v.parameter reg
  change ∀ z, ord (pull i z) = e * v.val z at hscale
  obtain ⟨t, ht⟩ := hits i u (moved_image i h _)
  have h1 := hscale t
  rw [ht, show ord u = 1 from disc.uniformizer] at h1
  rw [hscale, Int.eq_one_of_dvd_one he ⟨_, h1⟩, one_mul]

end LocalFactors
end Liu1912
