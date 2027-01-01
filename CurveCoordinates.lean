module

public import CurveIndex
public import CurveDisc
public import CurvePullback

/-! The local coordinate in Liu v3, pp. 371–372, 383–384. The group acts
on the whole finite affine preimage of a base neighbourhood. We fix any
complex parameter at x before choosing the parameter at c. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic PowerSeries CompletedFibre
open scoped Pointwise

variable (G : Type) [Group G] [Finite G] {A B : Type} [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra A B] [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
  [Algebra.FiniteType ℂ B] [Module.Finite A B] [Module.IsTorsionFree A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [IsGaloisGroup G A B]
  (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (c : p.primesOver B)
  (d : AdicCompletion p A ≃+* O) (hd : ComplexChart p d)

omit [Algebra ℂ A] [IsScalarTower ℂ A B] in
include hp in
theorem exists_chart_above :
    ∃ dc : AdicCompletion c.val B ≃+* O, ComplexChart c.val dc := by
  have : c.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal _ p
  exact CurveDisc.exists_disc c.val (Ideal.ne_bot_of_liesOver_of_ne_bot hp c.val)

include hd in
theorem ramified_coordinates (s : G) (h : ∀ g : G, g • c = c ↔ g = 1 ∨ g = s)
    (hs : s ≠ 1) :
    ∃ dc : AdicCompletion c.val B ≃+* O, ComplexChart c.val dc ∧
      dc.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom := by
  obtain ⟨e, he⟩ := exists_chart_above p hp c
  exact realize_power p hp c d hd e he discBaseChange discBaseChange_C
    (by rw [ramificationIdx_eq_two G p c s h hs, discBaseChange_X])

include hd in
theorem unramified_coordinates (h : ∀ g : G, g • c = c → g = 1) :
    ∃ dc : AdicCompletion c.val B ≃+* O, ComplexChart c.val dc ∧
      dc.toRingHom.comp (baseMap p B hp c) = d.toRingHom := by
  obtain ⟨e, he⟩ := exists_chart_above p hp c
  exact realize_power p hp c d hd e he (RingHom.id O) (fun _ => rfl)
    (by rw [ramificationIdx_eq_one G p c h, pow_one, RingHom.id_apply])

end Liu1912.Curve
