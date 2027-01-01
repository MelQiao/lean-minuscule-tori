module

public import CurveRecover

/-! Reconstruct the affine formal chart realizing a given point on the
generic fibre with its specified action. -/

@[expose] public section
noncomputable section
namespace Liu1912.Curve
open Quadratic CompletedFibre
open scoped Pointwise

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {G : Type} [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [IsGaloisGroup G A B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B] [Module.IsTorsionFree A B]
    [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ B]
    (p : Ideal A) [p.IsMaximal] (hp : p ≠ 0) (d : AdicCompletion p A ≃+* O)
    (hd : ComplexChart p d)
    (b : B →+* L) (h : ∀ x, b (algebraMap A B x) = baseChange (chartMap p d x : L))
    (s : G) (hn : s ≠ 1) (hb : ∀ z, b (s⁻¹ • z) = twist (b z))

include hp hd h hn hb in
theorem point_chart :
    ∃ c : p.primesOver B, (∀ g : G, g • c = c ↔ g = 1 ∨ g = s) ∧
      ∃ e : AdicCompletion c.val B ≃+* O, ComplexChart c.val e ∧
        (∀ z, (chartMap c.val e z : L) = b z) ∧
        e.toRingHom.comp (baseMap p B hp c) = discBaseChange.comp d.toRingHom := by
  obtain ⟨v, c, he, hv, hc, _, hs⟩ := specialize_quadratic p s hp d b h hn hb
  obtain ⟨dc, hdc, hd'⟩ := ramified_coordinates G p hp c d hd s hs hn
  obtain ⟨e, ⟨he', hv', hp'⟩, _⟩ := realize_point p hp c d v hv hc dc hd'
  refine ⟨c, hs, e, ?_, fun z => ?_, hp'⟩
  · rcases he' with rfl | rfl
    · exact hdc
    · intro z
      rw [RingEquiv.trans_apply, hdc, discTwist_C]
  · exact (congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (hv' z)).trans (he z)

end Liu1912.Curve
