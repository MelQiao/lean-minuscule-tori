module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-! A smooth curve has domain stalks even before its irreducibility is known.
A generator of the maximal ideal comes from a polynomial ring. Flatness
allows cancellation of a nonzero generator. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open IsLocalRing

theorem domain_of_generator {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    [Algebra R S] [Module.IsTorsionFree R S] [IsLocalRing S] [IsNoetherianRing S]
    (t : R) (h : maximalIdeal S = Ideal.span {algebraMap R S t}) : IsDomain S := by
  have hh := IsHausdorff.of_isLocalRing (maximalIdeal S) S
    (Ideal.IsMaximal.ne_top inferInstance)
  have : NoZeroDivisors S := by
    constructor
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    have step (x : S) (hx : x * b = 0) : algebraMap R S t ∣ x := by
      rw [← Ideal.mem_span_singleton, ← h]
      exact fun hu : IsUnit x => hb (hu.mul_right_eq_zero.mp hx)
    have ht : t ≠ 0 := by
      intro he
      have hd := step a hab
      rw [he, map_zero, zero_dvd_iff] at hd
      exact ha hd
    left
    apply hh.haus
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, h, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨x, rfl⟩ := step a hab
      rw [mul_assoc, ← Algebra.smul_def, smul_eq_zero] at hab
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih (hab.resolve_left ht) (fun he => ha (by rw [he, mul_zero])))
  exact NoZeroDivisors.to_isDomain S

variable {R A : Type} [CommRing R] [CommRing A] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsNoetherianRing R] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Algebra R A] [Algebra.Etale R A]

theorem etale_generator (q : Ideal A) [q.IsPrime] :
    ∃ t : R, maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap R (Localization.AtPrime q) t} := by
  let p := q.under R
  have hq1 : q.height ≤ 1 := by
    rw [← WithBot.coe_le_coe, WithBot.coe_one]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans (by
      simpa only [Ring.KrullDimLE, Order.krullDimLE_iff, ringKrullDim, Nat.cast_one] using
        (inferInstance : Ring.KrullDimLE 1 A))
  have hp1 : p.height ≤ 1 := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q] at hq1
    exact le_trans le_self_add hq1
  have : p.IsPrincipal := by
    by_cases hp : p = ⊥
    · rw [hp]
      infer_instance
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hp1
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hp)))
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  let t := Submodule.IsPrincipal.generator p
  have he : Ideal.span {t} = p := Submodule.IsPrincipal.span_singleton_generator p
  refine ⟨t, ?_⟩
  rw [← Algebra.IsUnramifiedAt.map_eq R p q, ← he, Ideal.map_span, Set.image_singleton]

theorem etale_local_domain (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) := by
  have := Module.Flat.trans R A (Localization.AtPrime q)
  obtain ⟨t, ht⟩ := etale_generator (R := R) q
  exact domain_of_generator t ht

end Liu1912.CurveScheme
