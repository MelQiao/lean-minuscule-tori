module

public import CurveSanity
public import CurveQuotientTest
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Adversarial checks. The square map on the affine line with only the
trivial action is finite and surjective but fails the orbit requirement.
The two maps at a moved point have equal orders yet different readings. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveExamples

open Polynomial
open scoped Polynomial

abbrev E : ℂ[X] →+* ℂ[X] := (expand ℂ 2).toRingHom

theorem finite_E : E.Finite := by
  have ft : E.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := C)
    have h : E.comp C = C := RingHom.ext fun _ => expand_C _ _
    rw [h]
    exact (RingHom.finiteType_algebraMap (A := ℂ) (B := ℂ[X])).mpr inferInstance
  refine RingHom.IsIntegral.to_finite ?_ ft
  let _ := E.toAlgebra
  have iX : IsIntegral ℂ[X] (X : ℂ[X]) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [← expand_X (R := ℂ)]
    exact isIntegral_algebraMap (R := ℂ[X]) (x := X)
  intro p
  change IsIntegral ℂ[X] p
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← expand_C 2 a]
    exact isIntegral_algebraMap (R := ℂ[X]) (x := C a)
  | add _ _ h k => exact h.add k
  | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul iX

open AlgebraicGeometry CategoryTheory CurveSpec CurveQuotient

abbrev π : space ℂ[X] ⟶ space ℂ[X] := Spec.map (CommRingCat.ofHom E)

theorem finite_double : AlgebraicGeometry.IsFinite π :=
  (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr finite_E

theorem surjective_double : AlgebraicGeometry.Surjective π :=
  ⟨finite_E.to_isIntegral.comap_surjective (expand_injective (by decide : 0 < 2))⟩

theorem two_points :
    letI : AlgebraicGeometry.IsFinite π := finite_double
    let ρ : Unit →* Aut (space ℂ[X]) := 1
    ∃ (hf : ∀ g, (ρ g).asIso.hom ≫ π = π) (y : space ℂ[X]),
      IsClosed {y} ∧ IsClosed {π y} ∧ AlgebraicGeometry.Surjective (label ρ π hf ()) ∧
      ¬ Function.Surjective (atLabel ρ π hf (I := Unit) y) := by
  intro ρ
  have : AlgebraicGeometry.IsFinite π := finite_double
  have hf : ∀ g, (ρ g).asIso.hom ≫ π = π := fun _ => Category.id_comp π
  have hm (x : ℂ) : (RingHom.ker (evalRingHom x)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, eval_C⟩
  have := (hm 1).isPrime
  have := (hm (-1)).isPrime
  let y := point (RingHom.ker (evalRingHom (1 : ℂ)))
  let z := point (RingHom.ker (evalRingHom (-1 : ℂ)))
  have hclosed : IsClosed {y} := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (hm _)
  have hclosed' : IsClosed {π y} := Set.image_singleton (f := π) ▸ π.isClosedMap _ hclosed
  refine ⟨hf, y, hclosed, hclosed', label_surjective ρ π hf (), ?_⟩
  intro h
  have hz : π z = π y := by
    apply PrimeSpectrum.ext
    ext p
    change eval (-1 : ℂ) (expand ℂ 2 p) = 0 ↔ eval (1 : ℂ) (expand ℂ 2 p) = 0
    simp only [expand_eval, neg_sq]
  obtain ⟨g, hg⟩ := (label_onto_iff ρ π hf (I := Unit) y).mp h z hz
  have e : z = y := hg
  have eq : RingHom.ker (evalRingHom (-1 : ℂ)) = RingHom.ker (evalRingHom (1 : ℂ)) :=
    congrArg PrimeSpectrum.asIdeal e
  have hm' : X + 1 ∈ RingHom.ker (evalRingHom (-1 : ℂ)) := by
    rw [RingHom.mem_ker, coe_evalRingHom]
    simp
  rw [eq, RingHom.mem_ker, coe_evalRingHom] at hm'
  norm_num at hm'

theorem D4_inverse_error :
    D4.reflections 0 (D4.reflections 1 0) = 2 ∧
    D4.reflections 1 (D4.reflections 0 0) = 5 ∧
    D4.reflections 0 (D4.reflections 1 0) ≠ D4.reflections 1 (D4.reflections 0 0) := by
  decide +kernel

theorem E6_inverse_error :
    E6.reflections 0 (E6.reflections 2 0) = 2 ∧
    E6.reflections 2 (E6.reflections 0 0) = 4 ∧
    E6.reflections 0 (E6.reflections 2 0) ≠ E6.reflections 2 (E6.reflections 0 0) := by
  decide +kernel

theorem finite_precision :
    let J : Ideal ℂ[X] := Ideal.span {(X : ℂ[X]) ^ 2}
    let Q : Ideal ℂ[X] := Ideal.span {(X : ℂ[X])}
    Ideal.Quotient.mk J X ≠ 0 ∧ (Ideal.Quotient.mk J X) ^ 2 = 0 ∧
    Ideal.Quotient.mk Q X = 0 := by
  intro J Q
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨?_, Ideal.subset_span (Set.mem_singleton _), Ideal.subset_span (Set.mem_singleton _)⟩
  intro h
  have hd : (X : ℂ[X]) ^ 2 ∣ X := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have bad := (X_pow_dvd_iff.mp hd) 1 (by decide)
  simp at bad

open CurveFibre CurveScheme Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  {dc : completedAt y ≃+* O} {s : G}

local notation "P" => (toBase ρ f hf I)

/-- Any chosen uniformizer at a moved label gives different pullbacks along
the two labels, even though their point and both orders coincide. -/
theorem distinct_readings (H : Reflected ρ f hf I y π d dc s)
    (j : I) (hj : s • j ≠ j) (v : completedAt (atLabel ρ f hf y j).val) (hv : Irreducible v) :
    ∃ a : Functions P (f y), Test P (atLabel ρ f hf y j) a ∧ a (atLabel ρ f hf y j) = v ∧
      atLabel ρ f hf y (s • j) = atLabel ρ f hf y j ∧
      read ρ f hf y (s • j) a ≠ read ρ f hf y j a ∧
      (dc (read ρ f hf y j a) : L).order = 1 ∧
      (dc (read ρ f hf y (s • j) a) : L).order = 1 := by
  obtain ⟨a, ht, he⟩ := prescribe P (atLabel ρ f hf y j) v hv
  obtain ⟨_, hord, htwist, _⟩ := H.test j ht
  refine ⟨a, ht, he, (H.same _ _).mpr (.inr rfl), ?_, hord hj⟩
  intro eq
  have h := htwist.symm.trans (congrArg dc eq)
  obtain ⟨b, hb⟩ := (disc_fixed_iff _).mp h
  have hh := (hord hj).1
  rw [← hb, order_discBaseChange] at hh
  omega

theorem no_surj_fixed (H : Reflected ρ f hf I y π d dc s)
    (j : I) (hj : s • j = j) :
    ¬ Function.Surjective (stalkPull (label ρ f hf j) y) := by
  obtain ⟨e, _, _, up⟩ := H.fixed j hj
  intro h
  obtain ⟨a, ha⟩ := h (dc.symm PowerSeries.X)
  have he := up a
  rw [ha, RingEquiv.apply_symm_apply] at he
  have h1 := order_coe_parameter (PowerSeries.irreducible_X (R := ℂ))
  rw [he, order_discBaseChange] at h1
  omega

end Liu1912.CurveExamples
