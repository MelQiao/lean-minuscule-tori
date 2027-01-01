module

public import SheetOrders

/-! Splitting the product of local fields along its given sheet projections. -/

@[expose] public section
noncomputable section
namespace Liu1912.LocalFactors.Cover
open Quadratic TensorProduct

theorem moved_parameter : involution u.toMul.val ≠ u.toMul.val := by
  intro h
  have he := even_fixed u (Additive.ext (Units.ext h))
  rw [show ord u = 1 from disc.uniformizer] at he
  obtain ⟨m, hm⟩ := he
  omega

/-- The even and odd parts give the two coefficients over the fixed field. -/
theorem expand (x : L) : ∃ a d : K, x = a • (1 : L) + d • u.toMul.val := by
  let t := u.toMul.val
  have hn : t - involution t ≠ 0 := sub_ne_zero.mpr moved_parameter.symm
  let d := (x - involution x) / (t - involution t)
  have sq (z : L) : involution (involution z) = z := twist_twice z
  have hd : involution d = d := by
    dsimp only [d]
    rw [map_div₀, map_sub, map_sub, sq, sq, ← neg_sub x, ← neg_sub t]
    exact neg_div_neg_eq (x - involution x) (t - involution t)
  have ha : involution (x - d * t) = x - d * t := by
    rw [map_sub, map_mul, hd]
    have h : d * (t - involution t) = x - involution x := div_mul_cancel₀ _ hn
    rw [mul_sub] at h
    calc
      _ = x - (d * t - d * involution t) - d * involution t := by rw [h]; abel
      _ = _ := by abel
  refine ⟨⟨_, (fixed_iff _).mp ha⟩, ⟨_, (fixed_iff _).mp hd⟩, ?_⟩
  change x = (x - d * t) * 1 + d * t
  rw [mul_one, sub_add_cancel]

theorem tensor_expand {A : Type} [CommRing A] [Algebra K A] (z : Split A) :
    ∃ a d : A, z = (1 : L) ⊗ₜ[K] a + u.toMul.val ⊗ₜ[K] d := by
  induction z using TensorProduct.inductionOn with
  | tmul l x =>
    obtain ⟨a, d, h⟩ := expand l
    exact ⟨a • x, d • x, by rw [h, add_tmul, smul_tmul, smul_tmul]⟩
  | add z w hz hw =>
    obtain ⟨a, d, rfl⟩ := hz
    obtain ⟨c, e, rfl⟩ := hw
    exact ⟨a + c, d + e, by rw [tmul_add, tmul_add, add_add_add_comm]⟩

variable {n r : ℕ}

/-- Interpolate the indicator of each sheet by multiplying normalized differences. -/
theorem interpolate {A M : Type} [CommRing A] [Field M] [Algebra M A]
    (f : A →ₐ[M] (Fin n → M)) (sep : ∀ i j, i ≠ j → ∃ a, f a i ≠ f a j) :
    Function.Surjective f := by
  classical
  have factors (i j : Fin n) : ∃ a, f a i = 1 ∧ (j ≠ i → f a j = 0) := by
    by_cases h : i = j
    · exact ⟨1, by simp, fun e => (e h.symm).elim⟩
    obtain ⟨a, ha⟩ := sep i j h
    refine ⟨(f a i - f a j)⁻¹ • (a - algebraMap M A (f a j)), ?_, ?_⟩
    · rw [map_smul, map_sub, f.commutes, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ha)
    · intro _
      rw [map_smul, map_sub, f.commutes, Pi.smul_apply, Pi.sub_apply]
      exact (congrArg (_ • ·) (sub_self (f a j))).trans (smul_zero _)
  choose a ha hb using factors
  intro g
  refine ⟨∑ i, g i • ∏ j, a i j, ?_⟩
  funext k
  simp only [map_sum, map_smul, map_prod, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.prod_eq_one (fun j _ => ha k j), smul_eq_mul, mul_one]
  · intro i _ hi
    rw [Finset.prod_eq_zero (f := fun c => f (a i c) k) (Finset.mem_univ k) (hb i k hi.symm), smul_zero]
  · simp

variable {Y : Type} {F : Y → Type} [∀ y, Field (F y)] [∀ y, Algebra K (F y)]
variable [NeZero n] {k : ℤ} {B : Table n r k} {b : Branch B} (C : Cover b F)

def evaluate : Split (∀ y, F y) →ₐ[L] (Fin n → L) :=
  AlgHom.pi fun j => Algebra.TensorProduct.lift (AlgHom.id L L) (C.projection j)
    (fun _ _ => Commute.all _ _)

theorem evaluate_tmul (l : L) (a : ∀ y, F y) (j : Fin n) :
    C.evaluate (l ⊗ₜ[K] a) j = l * C.projection j a :=
  Algebra.TensorProduct.lift_tmul (AlgHom.id L L) (C.projection j)
    (fun _ _ => Commute.all _ _) l a

theorem evaluate_surjective : Function.Surjective C.evaluate := by
  refine interpolate (M := L) (A := Split (∀ y, F y)) (n := n) C.evaluate ?_
  intro i j h
  have hn : C.projection i ≠ C.projection j := fun e => h (C.distinct e)
  rw [Ne, AlgHom.ext_iff, not_forall] at hn
  obtain ⟨a, ha⟩ := hn
  exact ⟨(1 : L) ⊗ₜ[K] a, by rw [evaluate_tmul, evaluate_tmul, one_mul, one_mul]; exact ha⟩

theorem projection_zero (a : ∀ y, F y) (h : ∀ j, C.projection j a = 0) : a = 0 := by
  funext y
  obtain ⟨p, rfl⟩ := C.label.surjective y
  induction p using Quotient.inductionOn with
  | _ j => exact (map_eq_zero_iff (C.inc j) (C.inc j).injective).mp (h j)

theorem evaluate_injective : Function.Injective C.evaluate := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, d, rfl⟩ := tensor_expand z
  have h (j : Fin n) : C.projection j a + u.toMul.val * C.projection j d = 0 := by
    have e := congrFun hz j
    rwa [map_add, Pi.add_apply, evaluate_tmul, evaluate_tmul, one_mul] at e
  have hd : d = 0 := by
    apply C.projection_zero
    intro j
    have act (v : ∀ y, F y) : C.projection (b.s j) v = involution (C.projection j v) :=
      C.action j v
    have e := congrArg involution (h (b.s j))
    have sq (x : L) : involution (involution x) = x := twist_twice x
    rw [map_add, map_mul, map_zero, act, act, sq, sq] at e
    by_contra hn
    exact moved_parameter (mul_right_cancel₀ hn (add_left_cancel (e.trans (h j).symm)))
  have ha : a = 0 := C.projection_zero _ (fun j => by simpa [hd] using h j)
  rw [ha, hd, tmul_zero, tmul_zero, add_zero]

/-- The splitting uses the specified pullback of each sheet. -/
def split : Split (∀ y, F y) ≃ₐ[L] (Fin n → L) :=
  AlgEquiv.ofBijective C.evaluate ⟨C.evaluate_injective, C.evaluate_surjective⟩

theorem split_tmul (l : L) (a : ∀ y, F y) (j : Fin n) :
    C.split (l ⊗ₜ[K] a) j = l * C.projection j a :=
  C.evaluate_tmul l a j

end Liu1912.LocalFactors.Cover
