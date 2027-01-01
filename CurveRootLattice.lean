module

public import CurveCartan
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! Integral relations on the full set of roots of a root pairing.
All formal Cartan vectors used below will come from this one set
of relations, independent of the cover. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based

variable {R : Type} [Fintype R] {V : Type} [AddCommGroup V]

def combine (x : R → V) : (R → ℤ) →+ V where
  toFun c := ∑ b, c b • x b
  map_zero' := by simp
  map_add' := by intro c d; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem combine_single [DecidableEq R] (x : R → V) (a : R) :
    combine x (Pi.single a 1) = x a := by
  change (∑ b, (Pi.single a 1 : R → ℤ) b • x b) = _
  simp [Pi.single_apply, ite_smul]

variable {M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

def relations : Set (R → ℤ) := (combine P.root).ker

variable {P} {x : R → ℂ} (hx : x ∈ space (relations P))

include hx in
theorem respects (c : R → ℤ) (hc : combine P.root c = 0) : combine x c = 0 := by
  have h : equations (relations P) x := hx
  change (∑ b, c b • x b) = _
  simpa only [zsmul_eq_mul] using h c hc

include hx in
theorem transfers (c d : R → ℤ) (h : combine P.root c = combine P.root d) :
    combine x c = combine x d :=
  sub_eq_zero.mp ((map_sub (combine x) c d).symm.trans
    (respects hx (c - d) (by rw [map_sub, h, sub_self])))

include hx in
theorem add {a b c : R} (h : P.root c = P.root a + P.root b) :
    x c = x a + x b := by
  classical
  have he := transfers hx (Pi.single c 1)
    (Pi.single a 1 + Pi.single b 1) (by rw [map_add, combine_single, combine_single, combine_single, h])
  rwa [map_add, combine_single, combine_single, combine_single] at he

include hx in
theorem opposite (a : R) : x (P.reflectionPerm a a) = -x a := by
  classical
  simpa only [map_neg, combine_single] using transfers hx (Pi.single (P.reflectionPerm a a) 1)
    (-Pi.single a 1) (by rw [map_neg, combine_single, combine_single, P.root_reflectionPerm,
      P.reflection_apply_self])

variable [P.IsCrystallographic]

include hx in
theorem formula (a b : R) :
    x (P.reflectionPerm a b) = x b - (P.pairingIn ℤ b a : ℂ) * x a := by
  classical
  have h := transfers hx (Pi.single (P.reflectionPerm a b) 1)
    (Pi.single b 1 - P.pairingIn ℤ b a • Pi.single a 1)
    (by rw [map_sub, map_zsmul, combine_single, combine_single, combine_single,
      P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ])
  rwa [map_sub, map_zsmul, combine_single, combine_single, combine_single, zsmul_eq_mul] at h

theorem reindex (y : R → V) (c : R → ℤ) (e : Equiv.Perm R) :
    combine y (c ∘ e.symm) = combine (y ∘ e) c := by
  change (∑ b, c (e.symm b) • y b) = ∑ b, c b • y (e b)
  rw [← Equiv.sum_comp e (fun b => c (e.symm b) • y b)]
  simp only [Equiv.symm_apply_apply]

omit [P.IsCrystallographic] in
include hx in
theorem stable_simple (a : R) : x ∘ P.reflectionPerm a ∈ space (relations P) := by
  intro c hc
  have e : combine P.root c = 0 := hc
  have hv : combine P.root (c ∘ (P.reflectionPerm a).symm) = 0 := by
    rw [reindex]
    have h := congrArg (P.reflection a) e
    change (∑ b, c b • P.root (P.reflectionPerm a b)) = 0
    change P.reflection a (∑ b, c b • P.root b) = _ at h
    simpa only [map_sum, map_zsmul, map_zero, P.root_reflectionPerm] using h
  have h := respects hx _ hv
  rw [reindex] at h
  change (∑ b, c b • (x ∘ P.reflectionPerm a) b) = 0 at h
  simpa only [zsmul_eq_mul] using h

omit [P.IsCrystallographic] in
theorem coordinate_equations {B : Type} [CommRing B] (τ : M →+ B) :
    equations (relations P) (fun b => τ (P.root b)) := by
  intro c hc
  have h := congrArg τ (show combine P.root c = 0 from hc)
  change τ (∑ b, c b • P.root b) = _ at h
  simpa only [map_sum, map_zsmul, map_zero, zsmul_eq_mul] using h

end Liu1912.Cartan.Based
