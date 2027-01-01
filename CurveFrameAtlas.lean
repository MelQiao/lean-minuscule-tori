module

public import CurveLocalFrame
public import CurveDifferentials

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme KaehlerDifferential

theorem has_differential_atlas {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    [Smooth π] [IsProper π] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    (W : {x : X // IsClosed {x}} → X.Opens) (hW : ∀ x, x.val ∈ W x) :
    ∃ F : DifferentialAtlas π, ∀ x, F.U x ≤ W x := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have := integral_of_smooth_connected π hdim.le
  choose U hU using fun x : {x : X // IsClosed {x}} =>
    exists_differential_frame π hdim x.val x.property (W x) (hW x)
  exact ⟨⟨U, fun x => (hU x).1, fun x => (hU x).2.2.1,
    fun x => (hU x).2.2.2.some⟩, fun x => (hU x).2.1⟩

theorem square_not_frame {A : Type} [CommRing A] [Algebra ℂ A]
    (z : A) (hz : ¬ IsUnit z) :
    ¬ ∃ b : A ≃ₗ[A] Ω[A⁄ℂ], b 1 = D ℂ A (z ^ 2) := by
  rintro ⟨b, hb⟩
  rw [sq, Derivation.leibniz, ← smul_add] at hb
  apply hz
  apply isUnit_of_dvd_one
  refine ⟨b.symm (D ℂ A z + D ℂ A z), ?_⟩
  apply b.injective
  rw [hb, ← smul_eq_mul, map_smul, LinearEquiv.apply_symm_apply]

end Liu1912.Cartan.Based
