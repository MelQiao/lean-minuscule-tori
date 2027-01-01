module

public import PhaseOneWeights

@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Referee
open Liu1912 Liu1912.Quadratic FreeAbelianGroup

def b : Branch D4.table := ⟨D4.localData, D4.table.s 1, .simple 1⟩
theorem pair : b.s 0 = 0 ∧ b.s 20 = 20 ∧ D4.table.data.value (of 0 + of 20) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [map_add, Data.value_of, Data.value_of]
  funext j
  change D4.weights 0 j + D4.weights 20 j = 0
  exact (by decide +kernel : ∀ i, D4.weights 0 i + D4.weights 20 i = 0) j

def t := u + u
theorem sigma_t : sigma t = t := by
  rw [t, map_add]
  apply Additive.ext
  apply Units.ext
  change (sigma u).toMul.val * (sigma u).toMul.val = u.toMul.val * u.toMul.val
  rw [sigma_u]
  exact neg_mul_neg u.toMul.val u.toMul.val

def bad (j : Fin 24) : U := (if j = 0 then t else 0) + (if j = 20 then t else 0)

theorem equivariant (j : Fin 24) : bad (b.s j) = disc.sigma (bad j) := by
  have h0 : b.s j = 0 ↔ j = 0 := by
    rw [← b.inv.injective.eq_iff (a := j) (b := 0), pair.1]
  have h20 : b.s j = 20 ↔ j = 20 := by
    rw [← b.inv.injective.eq_iff (a := j) (b := 20), pair.2.1]
  change bad (b.s j) = sigma (bad j)
  simp only [bad, h0, h20, map_add, apply_ite sigma, map_zero, sigma_t]

theorem sum_zero {n : ℕ} {M : Type} [AddCommGroup M] (x : M) (i j : Fin n)
    (φ : Fin n → ℤ) (h : φ i + φ j = 0) (f : Fin n → M)
    (he : ∀ l, f l = (if l = i then x else 0) + (if l = j then x else 0)) :
    (∑ l, φ l • f l) = 0 := by
  simp only [he, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib]
  simp [← add_smul, h]

theorem cancellation_general {n r : ℕ} [NeZero n] {k : ℤ} {B : Table n r k}
    (c : Branch B) (i j : Fin n) (hij : B.data.value (of i + of j) = 0)
    (f : Fin n → U) (hf : ∀ l, f (c.s l) = disc.sigma (f l))
    (he : ∀ l, f l = (if l = i then t else 0) + (if l = j then t else 0)) :
    c.product disc f hf = 0 := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro χ
  change (∑ l, χ.val (of l) • f l) = (0 : U)
  have h := χ.property (of i + of j) hij
  rw [map_add] at h
  exact sum_zero t i j (fun k => χ.val (of k)) h f he

theorem cancellation : b.product disc bad equivariant = 0 :=
  cancellation_general b 0 20 pair.2.2 bad equivariant (fun _ => rfl)

theorem changes_identity_divisor :
    ord (bad 0) = 2 ∧ ord (bad 20) = 2 ∧ ¬ (∀ j, ord (bad j) = b.pullOrder 0 j) := by
  have h : ord u = 1 := disc.uniformizer
  have h0 : ord (bad 0) = 2 := by simp [bad,t,h]
  have h20 : ord (bad 20) = 2 := by simp [bad,t,h]
  refine ⟨h0,h20, fun badorder => ?_⟩
  have he := badorder 0
  simp [h0, Branch.pullOrder] at he

theorem excludes_shift {R E : Type} [CommRing R] [Algebra K R] [CommRing E] [Algebra K E]
    (W : Weil R E) (S : Source b R) (σ : Fin 24 → E →ₐ[K] L)
    (hS : ∀ j, S.split (mon _ (of j)) = (W.coordinate (σ j)).val) :
    S.tuple (W.points.symm 1) ≠ bad := by
  intro he
  have h : (S.tuple (W.points.symm 1) 0).toMul.val = 1 := by
    change Quadratic.extend _ (S.split (mon _ (of 0))) = _
    rw [hS, Weil.evaluation, Equiv.apply_symm_apply, Units.val_one, map_one]
  rw [he] at h
  have he' := changes_identity_divisor.1
  change (bad 0).toMul.val.order = 2 at he'
  simp [h] at he'

end Referee
#check Referee.pair
#print axioms Referee.pair
#check Referee.sigma_t
#print axioms Referee.sigma_t
#check Referee.equivariant
#print axioms Referee.equivariant
#check Referee.sum_zero
#print axioms Referee.sum_zero
#check Referee.cancellation_general
#print axioms Referee.cancellation_general
#check Referee.cancellation
#print axioms Referee.cancellation
#check Referee.changes_identity_divisor
#print axioms Referee.changes_identity_divisor
#check Referee.excludes_shift
#print axioms Referee.excludes_shift
#check Referee.b
#print axioms Referee.b
#check Referee.t
#print axioms Referee.t
#check Referee.bad
#print axioms Referee.bad
