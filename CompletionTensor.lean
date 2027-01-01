module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Order.Setoid.Basic

/-! Finite base change to the completed base ring. The module completion
of D is compared with the ring completion at the extended ideal by using
the same Cauchy sequences. Multiplication is checked on pure tensors. -/

@[expose] public section
noncomputable section
namespace Liu1912.CompletionTensor

open AdicCompletion
open scoped TensorProduct

variable {A : Type} [CommRing A] (p : Ideal A) (D : Type) [CommRing D] [Algebra A D]

local notation "J" => p.map (algebraMap A D)

theorem filtration (n : ℕ) (x : D) :
    x ∈ (p ^ n • ⊤ : Submodule A D) ↔ x ∈ (J ^ n • ⊤ : Ideal D) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.smul_eq_mul, Ideal.mul_top]
  rfl

theorem cauchy_iff (f : ℕ → D) : IsAdicCauchy p D f ↔ IsAdicCauchy J D f := by
  simp only [IsAdicCauchy, SModEq.sub_mem, filtration p D]

/-- Reinterpret a module Cauchy sequence as a ring Cauchy sequence. -/
def sequence (f : AdicCauchySequence p D) : AdicCauchySequence J D :=
  ⟨f.val, (cauchy_iff p D f.val).mp f.property⟩

theorem sequence_surjective : Function.Surjective (sequence p D) :=
  fun f => ⟨⟨f.val, (cauchy_iff p D f.val).mpr f.property⟩, rfl⟩

theorem mk_eq (f g : AdicCauchySequence p D) :
    mk p D f = mk p D g ↔ mk J D (sequence p D f) = mk J D (sequence p D g) := by
  rw [AdicCompletion.ext_iff, AdicCompletion.ext_iff]
  apply forall_congr'
  intro n
  change (Submodule.Quotient.mk (p := (p ^ n • ⊤ : Submodule A D)) (f n) =
      Submodule.Quotient.mk (g n)) ↔
    (Submodule.Quotient.mk (p := (J ^ n • ⊤ : Ideal D)) (f n) =
      Submodule.Quotient.mk (g n))
  rw [Submodule.Quotient.eq, Submodule.Quotient.eq, filtration p D]

def comparison : AdicCompletion p D ≃+ AdicCompletion J D := by
  let e := Setoid.quotientKerEquivOfSurjective _ (mk_surjective p D)
  let d := Setoid.quotientKerEquivOfSurjective _ ((mk_surjective J D).comp
    (sequence_surjective p D))
  let h := (Quotient.congrRight (r := Setoid.ker (mk p D))
    (r' := Setoid.ker (mk J D ∘ sequence p D)) (mk_eq p D)).trans d
  refine ⟨e.symm.trans h, ?_⟩
  intro x y
  obtain ⟨f, rfl⟩ := mk_surjective p D x
  obtain ⟨g, rfl⟩ := mk_surjective p D y
  have he (a : AdicCauchySequence p D) :
      e.symm (mk p D a) = Quotient.mk (Setoid.ker (mk p D)) a :=
    e.symm_apply_apply (Quotient.mk (Setoid.ker (mk p D)) a)
  change h (e.symm (mk p D f + mk p D g)) = h (e.symm (mk p D f)) + h (e.symm (mk p D g))
  rw [← map_add, he, he, he]
  rfl

theorem comparison_mk (f : AdicCauchySequence p D) :
    comparison p D (mk p D f) = mk J D (sequence p D f) := by
  let e := Setoid.quotientKerEquivOfSurjective _ (mk_surjective p D)
  have he : e.symm (mk p D f) = Quotient.mk (Setoid.ker (mk p D)) f :=
    e.symm_apply_apply (Quotient.mk (Setoid.ker (mk p D)) f)
  simp only [comparison, AddEquiv.coe_mk, Equiv.trans_apply]
  rw [show (Setoid.quotientKerEquivOfSurjective _ (mk_surjective p D)).symm (mk p D f) = _
    from he]
  rfl

def scaled (a : AdicCauchySequence p A) (x : D) : AdicCauchySequence p D :=
  ⟨fun n => a n • x, by
    intro m n h
    rw [SModEq.sub_mem, ← sub_smul]
    have hm := SModEq.sub_mem.mp (a.property h)
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hm
    exact Submodule.smul_mem_smul hm (Submodule.mem_top : x ∈ (⊤ : Submodule A D))⟩

def baseChange : AdicCompletion p A ⊗[A] D →+ AdicCompletion J D :=
  (comparison p D).toAddMonoidHom.comp (ofTensorProduct p D).toAddMonoidHom

theorem baseChange_mk (a : AdicCauchySequence p A) (x : D) :
    baseChange p D (mk p A a ⊗ₜ[A] x) = mk J D (sequence p D (scaled p D a x)) :=
  comparison_mk p D (scaled p D a x)

theorem baseChange_tmul_mul (a b : AdicCompletion p A) (x y : D) :
    baseChange p D ((a ⊗ₜ[A] x) * (b ⊗ₜ[A] y)) =
      baseChange p D (a ⊗ₜ[A] x) * baseChange p D (b ⊗ₜ[A] y) := by
  obtain ⟨r, rfl⟩ := mk_surjective p A a
  obtain ⟨s, rfl⟩ := mk_surjective p A b
  rw [Algebra.TensorProduct.tmul_mul_tmul, show mk p A r * mk p A s = mk p A (r * s) from rfl,
    baseChange_mk, baseChange_mk, baseChange_mk]
  change mk J D _ = mk J D (_ * _)
  congr 1
  apply AdicCauchySequence.ext
  intro n
  change (r n * s n) • (x * y) = (r n • x) * (s n • y)
  simp only [Algebra.smul_def, map_mul]
  ac_rfl

theorem baseChange_mul (x y : AdicCompletion p A ⊗[A] D) :
    baseChange p D (x * y) = baseChange p D x * baseChange p D y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | tmul a d =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | tmul b e => exact baseChange_tmul_mul p D a b d e

variable [IsNoetherianRing A] [Module.Finite A D]

/-- Completing a finite algebra over a Noetherian ring amounts to extension
of scalars to the completion of the base. -/
def ringEquiv : AdicCompletion p A ⊗[A] D ≃+* AdicCompletion J D where
  toEquiv := (ofTensorProductEquivOfFiniteNoetherian p D).toEquiv.trans (comparison p D).toEquiv
  map_add' := map_add (baseChange p D)
  map_mul' := baseChange_mul p D

/-- At each level the image of a pure tensor is represented by aₙ • x. -/
theorem ringEquiv_mk_tmul (a : AdicCauchySequence p A) (x : D) :
    ringEquiv p D (mk p A a ⊗ₜ[A] x) = mk J D (sequence p D (scaled p D a x)) :=
  baseChange_mk p D a x

theorem ringEquiv_one_tmul (x : D) :
    ringEquiv p D (1 ⊗ₜ[A] x) = algebraMap D (AdicCompletion J D) x := by
  change comparison p D (ofTensorProduct p D (1 ⊗ₜ[A] x)) = _
  rw [ofTensorProduct_tmul, one_smul]
  exact comparison_mk p D ⟨fun _ => x, fun _ => rfl⟩

end Liu1912.CompletionTensor
