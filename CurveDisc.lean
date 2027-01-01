module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! Formal parameters at closed points of smooth affine complex curves
(Liu v3, Construction 19.3, Lemma 19.4 and p. 384). We work with the
Dedekind coordinate ring, without assuming anything about its completion. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveDisc
open PowerSeries
open AdicCompletion (evalₐ evalₐ_mk evalₐ_of ext_evalₐ liftRingHom evalₐ_liftRingHom)

variable {A : Type*} [CommRing A]

section
variable [IsDedekindDomain A] (p : Ideal A) [p.IsMaximal] {a : A}

/-- A parameter has the expected order in every infinitesimal neighbourhood. -/
theorem pow_notMem (hp : p ≠ 0) (ha₂ : a ∉ p ^ 2) (n : ℕ) :
    a ^ n ∉ p ^ (n + 1) := by
  intro h
  have hprime := Ideal.prime_of_isPrime hp (inferInstance : p.IsPrime)
  apply hprime.not_isUnit
  apply isUnit_of_dvd_one
  apply hprime.dvd_of_pow_dvd_pow_mul_pow_of_square_not_dvd (n := n) (b := Ideal.span {a})
  · simpa only [one_pow, one_mul, Ideal.span_singleton_pow, Ideal.dvd_span_singleton] using h
  · rwa [Ideal.dvd_span_singleton]

variable [Algebra ℂ A] [Algebra.FiniteType ℂ A]

omit [IsDedekindDomain A] in
theorem residue (x : A) : ∃ z : ℂ, x - algebraMap ℂ A z ∈ p := by
  let _ := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ p)
  obtain ⟨z, hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
    (Ideal.Quotient.mk p x)
  rw [IsScalarTower.algebraMap_apply ℂ A, Ideal.Quotient.algebraMap_eq] at hz
  exact ⟨z, Ideal.Quotient.eq.mp hz.symm⟩

/-- The class of a parameter raised to the n-th power spans the n-th graded piece. -/
theorem next_coeff (hp : p ≠ 0) (ha : a ∈ p) (ha₂ : a ∉ p ^ 2)
    (n : ℕ) {x : A} (hx : x ∈ p ^ n) :
    ∃ z : ℂ, x - a ^ n * algebraMap ℂ A z ∈ p ^ (n + 1) := by
  have hs : p ^ (n + 1) ⊔ Ideal.span {a ^ n} = p ^ n := by
    apply Ideal.eq_prime_pow_of_succ_lt_of_le hp
    · refine lt_of_le_not_ge le_sup_left ?_
      exact fun h => pow_notMem p hp ha₂ n
        ((Ideal.span_singleton_le_iff_mem _).mp (le_trans le_sup_right h))
    · exact sup_le (Ideal.pow_le_pow_right n.le_succ)
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow ha n))
  rw [← hs] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨z, hz⟩ := residue p b
  refine ⟨z, ?_⟩
  rw [add_sub_assoc, ← mul_sub]
  apply Ideal.add_mem _ hu
  rw [pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha n) hz
end

theorem nilpotent_ext {f g : PowerSeries ℂ →+* A}
    (hc : ∀ z : ℂ, f (C z) = g (C z)) (hx : f X = g X)
    {n : ℕ} (hn : g X ^ n = 0) : f = g := by
  have h : f.comp Polynomial.coeToPowerSeries.ringHom =
      g.comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro z
      simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C] using hc z
    · simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X] using hx
  apply RingHom.ext
  intro s
  rw [eq_X_pow_mul_shift_add_trunc n s, map_add, map_add, map_mul, map_mul, map_pow,
    map_pow, hx, hn, zero_mul, zero_mul, zero_add, zero_add]
  exact RingHom.congr_fun h (trunc n s)

variable [Algebra ℂ A] (p : Ideal A) {a : A}

/-- Substitution at the nilpotent class of a function vanishing at p. -/
def reduce (ha : a ∈ p) (n : ℕ) : PowerSeries ℂ →+* A ⧸ p ^ n :=
  let u : MvPowerSeries Unit (A ⧸ p ^ n) := MvPowerSeries.C (Ideal.Quotient.mk _ a)
  have h : HasSubst u := by
    change IsNilpotent (MvPowerSeries.constantCoeff u)
    refine ⟨n, ?_⟩
    simp only [u, MvPowerSeries.constantCoeff_C, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow ha n
  MvPowerSeries.constantCoeff.comp (substAlgHom h).toRingHom

theorem reduce_X (ha : a ∈ p) (n : ℕ) :
    reduce p ha n X = Ideal.Quotient.mk _ a := by
  simp only [reduce, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    substAlgHom_X, MvPowerSeries.constantCoeff_C]

theorem reduce_C (ha : a ∈ p) (n : ℕ) (z : ℂ) :
    reduce p ha n (C z) = Ideal.Quotient.mk _ (algebraMap ℂ A z) := by
  simp only [reduce, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  change MvPowerSeries.constantCoeff ((substAlgHom _) (algebraMap ℂ (PowerSeries ℂ) z)) = _
  rw [AlgHom.commutes]
  change MvPowerSeries.constantCoeff (MvPowerSeries.C (σ := Unit) (algebraMap ℂ (A ⧸ p ^ n) z)) = _
  rw [MvPowerSeries.constantCoeff_C, IsScalarTower.algebraMap_apply ℂ A,
    Ideal.Quotient.algebraMap_eq]

theorem compatible (ha : a ∈ p) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow p hmn).comp (reduce p ha n) = reduce p ha m := by
  apply nilpotent_ext (n := m)
  · intro z
    rw [RingHom.comp_apply, reduce_C, reduce_C]
    rfl
  · rw [RingHom.comp_apply, reduce_X, reduce_X]
    rfl
  · rw [reduce_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow ha m

variable [IsDedekindDomain A] [p.IsMaximal]

theorem reduce_surjective [Algebra.FiniteType ℂ A] (hp : p ≠ 0) (ha : a ∈ p)
    (ha₂ : a ∉ p ^ 2) (n : ℕ) : Function.Surjective (reduce p ha n) := by
  induction n with
  | zero =>
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
    simp
  | succ n ih =>
    intro x
    let π := Ideal.Quotient.factorPow p n.le_succ
    obtain ⟨f, hf⟩ := ih (π x)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x - reduce p ha (n + 1) f)
    have h : b ∈ p ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (Ideal.Quotient.mk _ b) = 0
      rw [hb, map_sub, sub_eq_zero, ← hf]
      exact (RingHom.congr_fun (compatible p ha n.le_succ) f).symm
    obtain ⟨z, hz⟩ := next_coeff p hp ha ha₂ n h
    refine ⟨X ^ n * C z + f, ?_⟩
    rw [map_add, map_mul, map_pow, reduce_X, reduce_C, ← map_pow, ← map_mul,
      ← eq_sub_iff_add_eq, ← hb, eq_comm, Ideal.Quotient.eq]
    exact hz

theorem reduce_eq_zero (hp : p ≠ 0) (ha : a ∈ p) (ha₂ : a ∉ p ^ 2)
    (n : ℕ) (f : PowerSeries ℂ) : reduce p ha n f = 0 ↔ X ^ n ∣ f := by
  constructor
  · intro h
    by_cases hf : f = 0
    · rw [hf]
      exact dvd_zero _
    have hn : n ≤ f.order.toNat := by
      by_contra! he
      rw [← X_pow_order_mul_divXPowOrder (f := f), map_mul,
        ((isUnit_divided_by_X_pow_order hf).map _).mul_left_eq_zero,
        map_pow, reduce_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at h
      exact pow_notMem p hp ha₂ _ (Ideal.pow_le_pow_right he h)
    exact (pow_dvd_pow _ hn).trans X_pow_order_dvd
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_pow, reduce_X, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n), zero_mul]

local notation "J" => (Ideal.span {(X : PowerSeries ℂ)})

theorem reduce_eq (hp : p ≠ 0) (ha : a ∈ p) (ha₂ : a ∉ p ^ 2)
    (n : ℕ) (f g : PowerSeries ℂ) :
    reduce p ha n f = reduce p ha n g ↔
      f ≡ g [SMOD (J ^ n • ⊤ : Ideal (PowerSeries ℂ))] := by
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero p hp ha ha₂, SModEq.sub_mem,
    Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

variable [Algebra.FiniteType ℂ A]

/-- The compatible substitutions induce an isomorphism on inverse limits. -/
theorem lift_bijective (hp : p ≠ 0) (ha : a ∈ p) (ha₂ : a ∉ p ^ 2) :
    Function.Bijective (liftRingHom p (reduce p ha) (compatible p ha)) := by
  constructor
  · intro f g h
    rw [IsHausdorff.eq_iff_smodEq (I := J)]
    intro n
    apply (reduce_eq p hp ha ha₂ n f g).mp
    simpa only [evalₐ_liftRingHom _ _ (compatible p ha)] using congrArg (evalₐ p n) h
  · intro x
    obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective p A x
    choose f hf using fun n =>
      reduce_surjective p hp ha ha₂ n (Ideal.Quotient.mk _ (r.val n))
    have hc : AdicCompletion.IsAdicCauchy J (PowerSeries ℂ) f := by
      intro m n hmn
      apply (reduce_eq p hp ha ha₂ m _ _).mp
      rw [hf m, ← compatible p ha hmn, RingHom.comp_apply, hf n]
      exact (AdicCompletion.Ideal.mk_eq_mk p hmn r).symm
    obtain ⟨g, hg⟩ := IsPrecomplete.prec' (I := J) f hc
    refine ⟨g, ext_evalₐ fun n => ?_⟩
    rw [evalₐ_liftRingHom _ _ (compatible p ha), evalₐ_mk, ← hf]
    exact ((reduce_eq p hp ha ha₂ n _ _).mpr (hg n)).symm

/-- One can prescribe the image of any chosen local parameter. -/
theorem exists_disc_at (ha : a ∈ p) (ha₂ : a ∉ p ^ 2) :
    ∃ d : AdicCompletion p A ≃+* PowerSeries ℂ,
      (∀ z : ℂ, d (algebraMap A _ (algebraMap ℂ A z)) = C z) ∧
      d (algebraMap A _ a) = X := by
  have hp : p ≠ 0 := by
    intro h
    exact ha₂ (by simpa [h] using ha)
  let e := RingEquiv.ofBijective _ (lift_bijective p hp ha ha₂)
  refine ⟨e.symm, fun z => e.symm_apply_eq.mpr ?_, e.symm_apply_eq.mpr ?_⟩
  · apply ext_evalₐ
    intro n
    change evalₐ p n (AdicCompletion.of p A (algebraMap ℂ A z)) =
      evalₐ p n (liftRingHom p _ (compatible p ha) (C z))
    rw [evalₐ_of, evalₐ_liftRingHom _ _ (compatible p ha), reduce_C]
  · apply ext_evalₐ
    intro n
    change evalₐ p n (AdicCompletion.of p A a) =
      evalₐ p n (liftRingHom p _ (compatible p ha) X)
    rw [evalₐ_of, evalₐ_liftRingHom _ _ (compatible p ha), reduce_X]

/-- The completion at a closed point of an affine complex Dedekind domain
admits a formal disc coordinate over the given complex constants. -/
theorem exists_disc (hp : p ≠ 0) :
    ∃ d : AdicCompletion p A ≃+* PowerSeries ℂ,
      ∀ z : ℂ, d (algebraMap A _ (algebraMap ℂ A z)) = C z := by
  obtain ⟨a, ha, ha₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ p hp
    (Ideal.IsMaximal.ne_top inferInstance) 1
  rw [pow_one] at ha
  obtain ⟨d, h, _⟩ := exists_disc_at p ha ha₂
  exact ⟨d, h⟩

end Liu1912.CurveDisc
