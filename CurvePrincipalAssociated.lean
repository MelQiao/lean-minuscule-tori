module

public import CurveHitAssociatedGraded
public import CurveHitTwistLinear
public import CurvePrincipalPoint

/-! Set-up 19.1(b)(ii) for the actual simultaneous eigenspaces. Comparing
with the pullback model recovers the original associated coefficients
in every differential frame. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme PairGlue TensorProduct

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {r : ℕ} {ι : Fin r ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin r) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}

abbrev Actions.AssociatedHitchin (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) :=
  Π₀ j, Hit.TwistSection (D.onPiece j) π d σ deck (degree B ι b j + 1)

def Actions.associatedHitchinEquiv (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) :
    D.AssociatedHitchin π d σ deck ≃ D.Hitchin π d σ deck :=
  Hit.twistGradedEquiv (fun j => ↥(pieces B ι b j)) (degree B ι b) D.onPiece π d σ deck

variable (h : D.AssociatedHitchin π d σ deck)

theorem Actions.associatedHitchin_apply (j : Exponent B ι b) :
    D.associatedHitchinEquiv π d σ deck h j = (h j).tensor :=
  Hit.twistGraded_apply (fun j => ↥(pieces B ι b j)) (degree B ι b) D.onPiece π d σ deck h j

set_option maxHeartbeats 1500000 in
theorem Actions.associated_coordinates (W : X.Opens) (w : IsAffineOpen W)
    (v : DifferentialFrame π W) (j : Exponent B ι b) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
    Hit.test _ _ (D.coordinates (D.associatedHitchinEquiv π d σ deck h) W w v j) =
      ((Hit.frameTwist (D.onPiece j) σ deck (degree B ι b j + 1) v le_rfl w).symm
        ((h j).form W w v)).val := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  rw [D.coordinates_test, D.associatedHitchin_apply]
  apply LinearMap.ext
  intro l
  let n := degree B ι b j + 1
  let a := (Hit.frameTwist (D.onPiece j) σ deck n v le_rfl w).symm ((h j).form W w v)
  have ha : Hit.frameTwist (D.onPiece j) σ deck n v le_rfl w a = (h j).form W w v :=
    LinearEquiv.apply_symm_apply _ _
  apply (Hit.write_bijective d n v le_rfl w).injective
  rw [← Hit.coord_spec d n _ v w, ← Hit.compareTwist_frame (D.onPiece j) σ deck n v le_rfl w a,
    ha]
  rfl

theorem Actions.associated_inFrame (F : DifferentialAtlas π) :
    D.inFrame C (D.associatedHitchinEquiv π d σ deck h) F =
      (D.slice C).twistedCharacteristic h F := by
  unfold Actions.inFrame Kostant.Slice.twistedCharacteristic
  exact congrArg (D.slice C).characteristicOf (funext fun j =>
    congrArg (fun s => Hit.BasisSection.atlas s F) (D.associatedHitchin_apply h j))

end Liu1912.Cartan.Based.Principal
