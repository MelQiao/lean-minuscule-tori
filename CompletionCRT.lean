module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A finite fibre with multiplicities. The product decomposition retains the
canonical reductions of every function, including at ramified points. -/

@[expose] public section
noncomputable section
namespace Liu1912.CompletionCRT
open AdicCompletion

variable {D : Type*} [CommRing D] {I J : Ideal D}

theorem compatible (h : I ≤ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
      ((Ideal.Quotient.factor (Ideal.pow_right_mono h n)).comp (evalₐ I n).toRingHom) =
      (Ideal.Quotient.factor (Ideal.pow_right_mono h m)).comp (evalₐ I m).toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := mk_surjective I D x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    evalₐ_mk, Ideal.Quotient.factor_mk]
  exact congrArg (Ideal.Quotient.factor (Ideal.pow_right_mono h m))
    (AdicCompletion.Ideal.mk_eq_mk I hmn a)

/-- Reduce an adic function at the same precision along an inclusion of ideals. -/
def project (h : I ≤ J) : AdicCompletion I D →+* AdicCompletion J D :=
  liftRingHom J (fun n =>
    (Ideal.Quotient.factor (Ideal.pow_right_mono h n)).comp (evalₐ I n).toRingHom) (compatible h)

theorem project_mk (h : I ≤ J) (a : AdicCauchySequence I D) (n : ℕ) :
    evalₐ J n (project h (mk I D a)) = Ideal.Quotient.mk (J ^ n) (a.val n) := by
  rw [project, evalₐ_liftRingHom _ _ (compatible h)]
  simp

theorem project_algebraMap (h : I ≤ J) (x : D) :
    project h (algebraMap D (AdicCompletion I D) x) = algebraMap D (AdicCompletion J D) x := by
  apply ext_evalₐ
  intro n
  change evalₐ J n (project h (of I D x)) = evalₐ J n (of J D x)
  rw [project, evalₐ_liftRingHom _ _ (compatible h)]
  simp

variable {ι : Type*} [Fintype ι] {q : ι → Ideal D} {e : ι → ℕ}
  (hq : Pairwise (Function.onFun IsCoprime q)) (he : ∀ i, 0 < e i)
  (hI : I = ∏ i, q i ^ e i)

include hq hI in
theorem pow_eq (n : ℕ) : I ^ n = ⨅ i, q i ^ (e i * n) := by
  rw [hI, ← Finset.prod_pow]
  simp only [← pow_mul]
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (s := Finset.univ) (J := fun i => q i ^ (e i * n)) (fun _ _ _ _ hij => (hq hij).pow)

include he hI in
theorem le_factor (i : ι) : I ≤ q i := by
  rw [hI]
  exact Ideal.prod_le_inf.trans ((Finset.inf_le (Finset.mem_univ i)).trans
    (Ideal.pow_le_self (he i).ne'))

include hq he hI in
theorem eval_project (i : ι) (a : AdicCauchySequence I D) (n : ℕ) :
    evalₐ (q i) (e i * n) (project (le_factor he hI i) (mk I D a)) =
      Ideal.Quotient.mk (q i ^ (e i * n)) (a.val n) := by
  rw [project_mk, Ideal.Quotient.eq]
  have h : I ^ n ≤ q i ^ (e i * n) := (pow_eq hq hI n).le.trans (iInf_le _ i)
  exact h (Ideal.Quotient.eq.mp
    (AdicCompletion.Ideal.mk_eq_mk I (Nat.le_mul_of_pos_left n (he i)) a))

include hq he hI in
theorem bijective :
    Function.Bijective (RingHom.pi fun i => project (le_factor he hI i)) := by
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := mk_surjective I D x
    obtain ⟨b, rfl⟩ := mk_surjective I D y
    apply ext_evalₐ
    intro n
    rw [evalₐ_mk, evalₐ_mk, Ideal.Quotient.eq, pow_eq hq hI, Submodule.mem_iInf]
    intro i
    rw [← Ideal.Quotient.eq, ← eval_project hq he hI, ← eval_project hq he hI]
    exact congrArg (evalₐ (q i) (e i * n)) (congrFun h i)
  · intro y
    choose a ha using fun i => mk_surjective (q i) D (y i)
    choose b hb using fun n : ℕ => Ideal.pi_quotient_surjective
      (I := fun i => q i ^ (e i * n)) (fun _ _ hij => (hq hij).pow)
      (fun i => Ideal.Quotient.mk _ ((a i).val (e i * n)))
    have hc : IsAdicCauchy I D b := by
      intro m n hmn
      change (Submodule.Quotient.mk (p := (I ^ m • ⊤ : Ideal D)) (b m)) =
        Submodule.Quotient.mk (b n)
      rw [show (I ^ m • ⊤ : Ideal D) = I ^ m by simp, Ideal.Quotient.mk_eq_mk,
        Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq, pow_eq hq hI, Submodule.mem_iInf]
      intro i
      have hle := Nat.mul_le_mul_left (e i) hmn
      rw [← Ideal.Quotient.eq, hb m i, ← AdicCompletion.Ideal.mk_eq_mk _ hle (a i)]
      exact congrArg (Ideal.Quotient.factorPow (q i) hle) (hb n i).symm
    refine ⟨mk I D ⟨b, hc⟩, ?_⟩
    funext i
    apply ext_evalₐ
    intro n
    change evalₐ (q i) n (project (le_factor he hI i) _) = evalₐ (q i) n (y i)
    refine (project_mk (le_factor he hI i) ⟨b, hc⟩ n).trans ?_
    rw [← ha i, evalₐ_mk]
    have hle := Nat.le_mul_of_pos_left n (he i)
    exact (congrArg (Ideal.Quotient.factorPow (q i) hle) (hb n i)).trans
      (AdicCompletion.Ideal.mk_eq_mk _ hle (a i))

/-- Completion along a finite product of pairwise coprime ideals with positive
multiplicities splits canonically into the completions of its factors. -/
def equiv (hq : Pairwise (Function.onFun IsCoprime q)) (he : ∀ i, 0 < e i)
    (hI : I = ∏ i, q i ^ e i) :
    AdicCompletion I D ≃+* ∀ i, AdicCompletion (q i) D :=
  RingEquiv.ofBijective _ (bijective hq he hI)

theorem equiv_apply (x : AdicCompletion I D) (i : ι) :
    equiv hq he hI x i = project (le_factor he hI i) x := rfl

theorem equiv_algebraMap (x : D) (i : ι) :
    equiv hq he hI (algebraMap D (AdicCompletion I D) x) i =
      algebraMap D (AdicCompletion (q i) D) x :=
  project_algebraMap (le_factor he hI i) x

end Liu1912.CompletionCRT
