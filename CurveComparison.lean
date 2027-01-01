module

public import CurveSource
public import CurveQuotientIndex

/-! Source side of Step 2 for the affine rings of a connected finite cover.
A coordinate at x is fixed before coordinates upstairs are constructed. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine
open Curve Quadratic LocalFactors CompletedFibre HahnSeries
open scoped Pointwise

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ A]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [Finite G] [IsGaloisGroup G A B]
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (c : p.primesOver B)
  (b : Branch T) (s : G)
  (d : AdicCompletion p A ≃+* O) (hd : ComplexChart p d)

abbrev quadraticScalars (d : AdicCompletion p A ≃+* O) : Algebra A K :=
  (baseDisc.comp (chartMap p d)).toAlgebra

abbrev splitScalars (d : AdicCompletion p A ≃+* O) : Algebra A L :=
  ((ofPowerSeries ℤ ℂ).comp (chartMap p d)).toAlgebra

include hp in
theorem ramified_in_chart (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : ∀ i, s • i = b.s i) (dc : discAt c ≃+* O)
    (eq : dc.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom) :
    let _ := quadraticScalars p d
    RamifiedAt G p c b s h hs dc := by
  let _ : Fact (p ≠ 0) := ⟨hp⟩
  have := quotient_dedekind G A B (Fin n)
  have := quotient_finite G A B (Fin n)
  have := quotient_finiteType G A B (Fin n)
  let _ := quadraticScalars p d
  let _ := (baseDisc.comp d.toRingHom).toAlgebra
  let _ := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) fun _ => rfl
  have : IsScalarTower A (AdicCompletion p A) K :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := AdicCompletion p A) (A := K) fun _ => rfl
  have := ramified_fraction p d
  refine ramified_model G p c b s dc d h hs rfl ?_
  intro a
  have he : dc (baseMap p B hp c (algebraMap A _ a)) = discBaseChange (chartMap p d a) :=
    DFunLike.congr_fun eq _
  rw [baseMap_apply] at he
  change (dc (algebraMap B _ (algebraMap A B a)) : L) = baseChange (chartMap p d a : L)
  rw [he, coe_discBaseChange]

include hp hd in
theorem ramified_comparison (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : ∀ i, s • i = b.s i) :
    let _ := quadraticScalars p d
    ∃ dc : discAt c ≃+* O, ComplexChart c.val dc ∧
      dc.toRingHom.comp (FormalMap.pull (algebraMap A B) (under_le p c)) =
        discBaseChange.comp d.toRingHom ∧
      (∀ x, dc (inertiaMap p c G s ((h s).mpr (.inr rfl)) x) = discTwist (dc x)) ∧
      RamifiedAt G p c b s h hs dc := by
  have hne : s ≠ 1 := by
    obtain ⟨j, hj⟩ := reflection_moves b
    intro he
    apply hj
    rw [← hs, he, one_smul]
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨dc, hdc, eq⟩ := ramified_coordinates G p hp c d hd s h hne
  exact ⟨dc, hdc, by rwa [← baseMap_eq_pull p hp c], inertia_sign p hp c G s _ hne d dc eq,
    ramified_in_chart G p hp c b s d h hs dc eq⟩

include hp in
theorem unramified_in_chart (h : ∀ g : G, g • c = c → g = 1) (dc : discAt c ≃+* O)
    (eq : dc.toRingHom.comp (baseMap p B hp c) = d.toRingHom) :
    let _ := splitScalars p d
    UnramifiedAt (n := n) G p c dc := by
  let _ : Fact (p ≠ 0) := ⟨hp⟩
  have := quotient_dedekind G A B (Fin n)
  have := quotient_finite G A B (Fin n)
  have := quotient_finiteType G A B (Fin n)
  let _ := splitScalars p d
  let _ := ((ofPowerSeries ℤ ℂ).comp d.toRingHom).toAlgebra
  have : IsScalarTower A (AdicCompletion p A) L :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := AdicCompletion p A) (A := L) fun _ => rfl
  have := unramified_fraction p d
  refine unramified_model G p c dc d h rfl ?_
  intro a
  have he : dc (baseMap p B hp c (algebraMap A _ a)) = chartMap p d a := DFunLike.congr_fun eq _
  rw [baseMap_apply] at he
  exact congrArg (ofPowerSeries ℤ ℂ) he

include hp hd in
theorem unramified_comparison (h : ∀ g : G, g • c = c → g = 1) :
    let _ := splitScalars p d
    ∃ dc : discAt c ≃+* O, ComplexChart c.val dc ∧
      dc.toRingHom.comp (FormalMap.pull (algebraMap A B) (under_le p c)) = d.toRingHom ∧
      UnramifiedAt (n := n) G p c dc := by
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  obtain ⟨dc, hdc, eq⟩ := unramified_coordinates G p hp c d hd h
  exact ⟨dc, hdc, by rwa [← baseMap_eq_pull p hp c],
    unramified_in_chart (n := n) G p hp c d h dc eq⟩

end Liu1912.Fibre.Affine
