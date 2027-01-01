module

public import CurveFrameRestriction
public import CurveConnected
public import CurveDisc
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential

section
open MvPolynomial

theorem sub_constant_nonzero {n : ℕ} (i : Fin n) (a : ℂ) :
    (X i - C a : MvPolynomial (Fin n) ℂ) ≠ 0 := by
  intro h
  have e := congrArg (pderiv i) (sub_eq_zero.mp h)
  rw [pderiv_X_self, pderiv_C] at e
  exact one_ne_zero e

theorem height_two_of_two_variables {n : ℕ} {A : Type} [CommRing A]
    (f : MvPolynomial (Fin n) ℂ →+* A)
    (p : Ideal A) [p.IsPrime]
    (h : ∀ i, ∃ c : ℂ, f (X i) - f (C c) ∈ p)
    (i j : Fin n) (hij : j ≠ i) :
    2 ≤ (p.comap f).height := by
  obtain ⟨a, ha⟩ := h i
  obtain ⟨b, hb⟩ := h j
  let r := aeval (R := ℂ) (fun t : Fin n => if t = i then C a else (X t : MvPolynomial (Fin n) ℂ))
  have r₁ : r (X i) = C a := by simp [r]
  have r₂ : r (X j) = X j := by simp [r, hij]
  have rc (c : ℂ) : r (C c) = C c := by simp [r]
  have : (RingHom.ker r).IsPrime := RingHom.ker_isPrime r
  have hr : RingHom.ker r ≠ ⊥ := by
    intro e
    have he : X i - C a ∈ RingHom.ker r := by
      rw [RingHom.mem_ker, map_sub, r₁, rc, sub_self]
    rw [e, Ideal.mem_bot] at he
    exact sub_constant_nonzero i a he
  let k := (Ideal.Quotient.mk p).comp f
  have hk : k.comp r.toRingHom = k := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact congrArg k (rc c)
    intro t
    change k (r (X t)) = k (X t)
    by_cases ht : t = i
    · subst t
      rw [r₁]
      exact (Ideal.Quotient.eq.mpr ha).symm
    simp [r, ht]
  have hrp : RingHom.ker r < p.comap f := by
    refine lt_of_le_not_ge ?_ ?_
    · intro y hy
      rw [RingHom.mem_ker] at hy
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      change k y = 0
      exact (DFunLike.congr_fun hk y).symm.trans ((congrArg k hy).trans (map_zero k))
    intro e
    have he := e (show X j - C b ∈ p.comap f by rw [Ideal.mem_comap, map_sub]; exact hb)
    rw [RingHom.mem_ker, map_sub, r₂, rc] at he
    exact sub_constant_nonzero j b he
  have h1 : 1 ≤ (RingHom.ker r).height :=
    Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hr)
  exact (show (2 : ℕ∞) = 1 + 1 from by norm_num).le.trans
    ((add_le_add_left h1 _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hrp))

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [Ring.KrullDimLE 1 A] (p : Ideal A) [p.IsMaximal]

theorem one_variable {n : ℕ} (f : MvPolynomial (Fin n) ℂ →+* A)
    (hf : f.comp C = algebraMap ℂ A) (he : f.Etale) (hp : p ≠ ⊥) : n = 1 := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h : (algebraMap ℂ A).Etale := by
      rw [← hf, ← isEmptyRingEquiv_symm_toRingHom]
      exact RingHom.Etale.respectsIso.2 _ _ he
    have : Algebra.Etale ℂ A := (RingHom.etale_algebraMap).mp h
    apply hp
    exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := ℂ) _ _ bot_le
      ((Ideal.eq_bot_of_prime ((⊥ : Ideal A).under ℂ)).trans (Ideal.eq_bot_of_prime (p.under ℂ)).symm)
      |>.symm
  have le : n ≤ 1 := by
    by_contra! h
    let _ := f.toAlgebra
    have : Algebra.Etale (MvPolynomial (Fin n) ℂ) A := he
    have hp1 : p.height ≤ 1 := by
      rw [← WithBot.coe_le_coe, WithBot.coe_one]
      exact Ideal.height_le_ringKrullDim_of_isPrime.trans (by
        simpa only [Ring.KrullDimLE, Order.krullDimLE_iff, ringKrullDim, Nat.cast_one] using
          (inferInstance : Ring.KrullDimLE 1 A))
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    have hq : (p.comap f).height ≤ 1 := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
        (p.under (MvPolynomial (Fin n) ℂ)) p] at hp1
      exact le_trans le_self_add hp1
    have res (i : Fin n) : ∃ c : ℂ, f (X i) - f (C c) ∈ p := by
      obtain ⟨a, ha⟩ := CurveDisc.residue p (f (X i))
      exact ⟨a, by rw [← RingHom.comp_apply, hf]; exact ha⟩
    have h2 := height_two_of_two_variables f p res ⟨0, by omega⟩ ⟨1, h⟩ (by simp)
    exact (show ¬ (2 : ℕ∞) ≤ 1 by norm_num) (h2.trans hq)
  omega

set_option maxHeartbeats 1200000 in
theorem local_coordinate (h : (algebraMap ℂ A).IsStandardSmooth)
    (hp : p ≠ ⊥) :
    ∃ (z : A) (b : A ≃ₗ[A] Ω[A⁄ℂ]), b 1 = D ℂ A z := by
  obtain ⟨n, g, hg, he⟩ := h.exists_etale_mvPolynomial
  obtain rfl := one_variable p g hg he hp
  let _ := g.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin 1) ℂ) A := he
  have : IsScalarTower ℂ (MvPolynomial (Fin 1) ℂ) A :=
    IsScalarTower.of_algebraMap_eq' hg.symm
  refine ⟨g (X 0), differential_base_change (R := ℂ) (A := MvPolynomial (Fin 1) ℂ) (B := A)
    (X (0 : Fin 1)) ?_⟩
  exact ⟨(Finsupp.uniqueLinearEquiv (MvPolynomial (Fin 1) ℂ) (MvPolynomial (Fin 1) ℂ) (0 : Fin 1)).symm.trans
    (mvPolynomialBasis ℂ (Fin 1)).repr.symm, mvPolynomialBasis_apply ℂ (Fin 1) 0⟩

end

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [Smooth π] [AlgebraicGeometry.IsIntegral X]

theorem exists_differential_frame (hdim : topologicalKrullDim X = 1) (x : X) (hx : IsClosed {x})
    (W : X.Opens) (hxW : x ∈ W) :
    ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧ IsAffineOpen U ∧ Nonempty (DifferentialFrame π U) := by
  obtain ⟨T, _, V, hV, hxV, e, h⟩ := Smooth.exists_isStandardSmooth π x
  have ht : T = ⊤ := by
    apply top_unique
    intro z _
    rw [Subsingleton.elim z (π x)]
    exact e hxV
  subst T
  have h' : (constants π V).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.2 _
      (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv h
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let _ := (constants π V).toAlgebra
  have := finiteType_sections π hV
  have := dimension_sections hV hdim.le
  obtain ⟨hmax, hp⟩ := closed_prime hV ⟨x, hxV⟩ hx (by rw [hdim]; exact zero_lt_one)
  obtain ⟨z, b, hb⟩ := local_coordinate _ h' hp
  let a := DifferentialFrame.of_basis π hV z ⟨b, hb⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hu⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (V ⊓ W : X.Opens) from ⟨hxV, hxW⟩)
      (V ⊓ W : X.Opens).isOpen
  have huv : U ≤ V := fun y hy => (hu hy).1
  exact ⟨U, hxU, (fun y hy => (hu hy).2), hU,
    ⟨DifferentialFrame.of_basis π hU (X.presheaf.map (homOfLE huv).op a.z) (a.basis U huv hU)⟩⟩

end Liu1912.Cartan.Based
