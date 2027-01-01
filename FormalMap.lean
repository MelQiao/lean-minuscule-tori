module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Pullback of arbitrary formal functions, defined at every finite precision. -/

@[expose] public section
noncomputable section
namespace Liu1912.FormalMap
open AdicCompletion

variable {A B : Type} [CommRing A] [CommRing B] {p : Ideal A} {q : Ideal B}
  (f : A →+* B) (h : p ≤ q.comap f)

theorem powers (h : p ≤ q.comap f) (n : ℕ) : p ^ n ≤ (q ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) n

def atLevel (h : p ≤ q.comap f) (n : ℕ) : AdicCompletion p A →+* B ⧸ q ^ n :=
  (Ideal.quotientMap (q ^ n) f (powers f h n)).comp (evalₐ p n).toRingHom

theorem atLevel_mk (x : AdicCauchySequence p A) (n : ℕ) :
    atLevel f h n (mk p A x) = Ideal.Quotient.mk _ (f (x.val n)) := by
  simp [atLevel, Ideal.quotientMap_mk]

theorem compatible {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow q hmn).comp (atLevel f h n) = atLevel f h m := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective p A a
  rw [RingHom.comp_apply, atLevel_mk, atLevel_mk]
  exact congrArg (Ideal.quotientMap (q ^ m) f (powers f h m))
    (AdicCompletion.Ideal.mk_eq_mk p hmn x)

def pull (h : p ≤ q.comap f) : AdicCompletion p A →+* AdicCompletion q B :=
  liftRingHom q (atLevel f h) (compatible f h)

theorem pull_eval (x : AdicCompletion p A) (n : ℕ) :
    evalₐ q n (pull f h x) = Ideal.quotientMap _ f (powers f h n) (evalₐ p n x) :=
  evalₐ_liftRingHom q _ (compatible f h) n x

theorem pull_affine (x : A) :
    pull f h (algebraMap A _ x) = algebraMap B (AdicCompletion q B) (f x) := by
  apply ext_evalₐ
  intro n
  change evalₐ q n (pull f h (of p A x)) = evalₐ q n (of q B (f x))
  rw [pull_eval, evalₐ_of, evalₐ_of, Ideal.quotientMap_mk]

theorem approx [IsNoetherianRing A] (x : AdicCauchySequence p A) (n : ℕ) :
    mk p A x - algebraMap A (AdicCompletion p A) (x.val n) ∈
      (p ^ n).map (algebraMap A (AdicCompletion p A)) := by
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
    pow_smul_top_eq_ker_eval (IsNoetherian.noetherian p), LinearMap.mem_ker, map_sub, sub_eq_zero]
  rfl

theorem unique [IsNoetherianRing A] (g : AdicCompletion p A →+* AdicCompletion q B)
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap B _ (f a)) :
    g = pull f h := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective p A a
  apply ext_evalₐ
  intro n
  let u := (evalₐ q n).toRingHom.comp g
  have hk : (p ^ n).map (algebraMap A (AdicCompletion p A)) ≤ RingHom.ker u := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change evalₐ q n (g (algebraMap A _ r)) = 0
    rw [hg]
    change evalₐ q n (of q B (f r)) = 0
    rw [evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
    exact powers f h n hr
  have r := hk (approx x n)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at r
  change evalₐ q n (g (mk p A x)) = evalₐ q n (g (algebraMap A _ (x.val n))) at r
  rw [r, hg, pull_eval, evalₐ_mk, Ideal.quotientMap_mk]
  exact evalₐ_of q n _

end Liu1912.FormalMap
