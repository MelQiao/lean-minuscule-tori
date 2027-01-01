module

public import CurveCoordinates
public import FormalMap
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! The actual pullback of a prescribed parameter, and its two choices of square root. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries CompletedFibre
open scoped Pointwise

variable {A B : Type} [CommRing A] [CommRing B] [IsDedekindDomain A]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0)

include hp in
theorem prescribe [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (t : AdicCompletion p A) (ht : Irreducible t) :
    ∃ d : AdicCompletion p A ≃+* O, ComplexChart p d ∧ d t = X := by
  obtain ⟨r, hr⟩ := CurveDisc.exists_disc p hp
  have hi : Irreducible (r t) := ht.map r
  have eq : Ideal.span {r t} = (Ideal.span {X} : Ideal O) ^ 1 := by
    rw [pow_one, ← hi.maximalIdeal_eq, ← (irreducible_X (R := ℂ)).maximalIdeal_eq]
  obtain ⟨w, hw, hC⟩ := coordinate_of_span zero_lt_one _ eq
  rw [pow_one] at hw
  refine ⟨r.trans w.symm, fun z => ?_, ?_⟩
  · rw [RingEquiv.trans_apply, hr, RingEquiv.symm_apply_eq, hC]
  · rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hw]

variable [Algebra A B] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B]
  (c : p.primesOver B)

omit [IsDedekindDomain A] [p.IsMaximal] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B] in
theorem under_le : p ≤ c.val.comap (algebraMap A B) := (Ideal.over_def c.val p).le

theorem baseMap_eq_pull :
    baseMap p B hp c = FormalMap.pull (algebraMap A B) (under_le p c) :=
  FormalMap.unique _ _ _ (baseMap_apply p hp c)

variable (G : Type) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
  [IsGaloisGroup G A B]

omit [IsDedekindDomain A] [p.IsMaximal] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B] [Finite G] [IsGaloisGroup G A B] in
theorem smul_le (g : G) :
    c.val ≤ (g • c).val.comap (MulSemiringAction.toRingHom G B g) := by
  intro x hx
  change g • x ∈ g • c.val
  rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

def transport (g : G) : AdicCompletion c.val B →+* AdicCompletion (g • c).val B :=
  FormalMap.pull (MulSemiringAction.toRingHom G B g) (smul_le p c G g)

omit [IsDedekindDomain A] [p.IsMaximal] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B] [Finite G] [IsGaloisGroup G A B] in
theorem transport_apply (g : G) (x : B) :
    transport p c G g (algebraMap B _ x) = algebraMap B _ (g • x) :=
  FormalMap.pull_affine _ _ _

omit [Finite G] [IsGaloisGroup G A B] in
theorem transport_base (g : G) :
    (transport p c G g).comp (baseMap p B hp c) = baseMap p B hp (g • c) := by
  rw [baseMap_eq_pull p hp (g • c)]
  apply FormalMap.unique
  intro a
  rw [RingHom.comp_apply, baseMap_apply, transport_apply]
  simp [Algebra.algebraMap_eq_smul_one, smul_comm g]

variable (s : G) (hs : s • c = c)

def inertiaMap (hs : s • c = c) : AdicCompletion c.val B →+* AdicCompletion c.val B :=
  FormalMap.pull (MulSemiringAction.toRingHom G B s)
    (show c.val ≤ c.val.comap (MulSemiringAction.toRingHom G B s) by
      have h := smul_le p c G s
      rwa [hs] at h)

omit [IsDedekindDomain A] [p.IsMaximal] [IsDedekindDomain B] [Module.Finite A B]
  [Module.IsTorsionFree A B] [Finite G] [IsGaloisGroup G A B] in
theorem inertia_affine (x : B) :
    inertiaMap p c G s hs (algebraMap B _ x) = algebraMap B _ (s • x) :=
  FormalMap.pull_affine _ _ _

omit [Finite G] [IsGaloisGroup G A B] in
theorem inertia_base : (inertiaMap p c G s hs).comp (baseMap p B hp c) = baseMap p B hp c := by
  refine Eq.trans ?_ (baseMap_eq_pull p hp c).symm
  apply FormalMap.unique
  intro a
  rw [RingHom.comp_apply, baseMap_apply, inertia_affine]
  simp [Algebra.algebraMap_eq_smul_one, smul_comm s]

omit [Finite G] in
theorem inertia_sign (hne : s ≠ 1) (d : AdicCompletion p A ≃+* O)
    (dc : AdicCompletion c.val B ≃+* O)
    (hdc : dc.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom)
    (x : AdicCompletion c.val B) :
    dc (inertiaMap p c G s hs x) = discTwist (dc x) := by
  let r := inertiaMap p c G s hs
  let f := dc.toRingHom.comp (r.comp dc.symm.toRingHom)
  have fix (a : O) : f (discBaseChange a) = discBaseChange a := by
    obtain ⟨b, rfl⟩ := d.surjective a
    have h : dc (baseMap p B hp c b) = discBaseChange (d b) := DFunLike.congr_fun hdc b
    have hb : r (baseMap p B hp c b) = baseMap p B hp c b :=
      DFunLike.congr_fun (inertia_base p hp c G s hs) b
    change dc (r (dc.symm _)) = _
    rw [← h, RingEquiv.symm_apply_apply, hb]
  have atx (z) : f (dc z) = dc (r z) := by
    change dc (r (dc.symm (dc z))) = _
    rw [RingEquiv.symm_apply_apply]
  rcases over_square f fix with he | he
  · exfalso
    apply hne
    let _ : FaithfulSMul G B := IsGaloisGroup.faithful A
    have hm : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
    have := IsHausdorff.of_isDomain c.val hm.ne_top
    apply FaithfulSMul.eq_of_smul_eq_smul (α := B)
    intro b
    rw [one_smul]
    apply (CompletedOrder.affine_injective c.val dc)
    have h : dc (inertiaMap p c G s hs (algebraMap B _ b)) = dc (algebraMap B _ b) :=
      (atx _).symm.trans (DFunLike.congr_fun he _)
    rw [inertia_affine] at h
    exact congrArg (HahnSeries.ofPowerSeries ℤ ℂ) h
  · exact (atx x).symm.trans (DFunLike.congr_fun he _)

variable [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]

include hp in
/-- The pullback on the formal neighbourhood, for the given t, together
with the actual action of the stabilizer on a square root. -/
theorem square_parameter (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s) (hne : s ≠ 1)
    (t : AdicCompletion p A) (ht : Irreducible t) :
    ∃ u : AdicCompletion c.val B, Irreducible u ∧
      FormalMap.pull (algebraMap A B) (under_le p c) t = u ^ 2 ∧
      inertiaMap p c G s ((h s).mpr (.inr rfl)) u = -u ∧
      ∀ w : AdicCompletion c.val B,
        FormalMap.pull (algebraMap A B) (under_le p c) t = w ^ 2 → w = u ∨ w = -u := by
  obtain ⟨d, hd, ht'⟩ := prescribe p hp t ht
  obtain ⟨dc, _, hdc⟩ := ramified_coordinates G p hp c d hd s h hne
  have : IsDomain (AdicCompletion c.val B) := dc.injective.isDomain dc.toRingHom
  let u := dc.symm X
  have hu : dc u = X := dc.apply_symm_apply _
  have eq : FormalMap.pull (algebraMap A B) (under_le p c) t = u ^ 2 := by
    rw [← baseMap_eq_pull p hp c]
    apply dc.injective
    have he : dc (baseMap p B hp c t) = discBaseChange (d t) := DFunLike.congr_fun hdc t
    rw [he, ht', discBaseChange_X, map_pow, hu]
  refine ⟨u, irreducible_X.map dc.symm, eq, ?_, fun w hw => ?_⟩
  · apply dc.injective
    rw [inertia_sign p hp c G s _ hne d dc hdc, map_neg, hu, discTwist_X]
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp (hw.symm.trans eq)

include hp in
theorem unramified_parameter (h : ∀ g : G, g • c = c → g = 1)
    (t : AdicCompletion p A) (ht : Irreducible t) :
    Irreducible (FormalMap.pull (algebraMap A B) (under_le p c) t) := by
  obtain ⟨d, hd, ht'⟩ := prescribe p hp t ht
  obtain ⟨dc, _, hdc⟩ := unramified_coordinates G p hp c d hd h
  rw [← baseMap_eq_pull p hp c, ← MulEquiv.irreducible_iff dc]
  have he : dc (baseMap p B hp c t) = d t := DFunLike.congr_fun hdc t
  rw [he, ht']
  exact irreducible_X

end Liu1912.Curve
