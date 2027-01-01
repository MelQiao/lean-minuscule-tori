module

public import CurvePrincipalSlice
public import CurveHitGraded
public import CurveHitchin

/-! The Higgs element f₋ + h as a Lie-valued tensor. Its point
of the invariant quotient evaluates the actual polynomial on the
Lie algebra. Input sections are given on the full affine basis,
before selecting an atlas. -/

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
    {U : Type} [CommRing U] [Algebra ℂ U]

def higgs (x : ∀ j, pieces B ι b j ⊗[ℂ] U) : L ⊗[ℂ] U :=
  lowering b ⊗ₜ[ℂ] (1 : U) + ∑ j, ((pieces B ι b j).subtype.rTensor U) (x j)

omit [P.IsCrystallographic] in
theorem test_higgs (x : ∀ j, pieces B ι b j ⊗[ℂ] U) (l : Module.Dual ℂ L) :
    Hit.test L U (higgs x) l = algebraMap ℂ U (l (lowering b)) +
      ∑ j, Hit.test (pieces B ι b j) U (x j) (l.comp (pieces B ι b j).subtype) := by
  rw [higgs, map_add, LinearMap.add_apply, Hit.test_tmul, Algebra.smul_def, mul_one,
    map_sum, LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  induction x j using TensorProduct.inductionOn with
  | tmul y z => rw [LinearMap.rTensor_tmul, Hit.test_tmul, Hit.test_tmul, LinearMap.comp_apply]
  | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]

theorem Actions.tensor_image (x : ∀ j, pieces B ι b j ⊗[ℂ] U) :
    (D.slice C).liePoint (fun j => Hit.test _ U (x j)) =
      SymmetricAlgebra.lift (Hit.test L U (higgs x)) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change (D.slice C).liePoint _ (SymmetricAlgebra.ι ℂ _ l) =
    SymmetricAlgebra.lift _ (SymmetricAlgebra.ι ℂ _ l)
  rw [D.slice_formula, SymmetricAlgebra.lift_ι_apply, test_higgs]
  rfl

abbrev Actions.Hitchin {X Z : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) :=
  Π₀ j, Hit.BasisSection (D.onPiece j) π d σ deck (degree B ι b j + 1)

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {F : DifferentialAtlas π}
    (h : D.Hitchin π d σ deck)

def Actions.inFrame (F : DifferentialAtlas π) : Section η π d σ deck F :=
  (D.slice C).characteristicOf (fun j => (h j).atlas F)

def Actions.coordinates (W : X.Opens) (w : IsAffineOpen W) (v : DifferentialFrame π W) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
    ∀ j, pieces B ι b j ⊗[ℂ] Γ(Z, d ⁻¹ᵁ W) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  fun j => (Hit.lineFrame d (degree B ι b j + 1) v le_rfl w).symm.toLinearMap.lTensor _
    ((h j).form W w v)

theorem Actions.coordinates_test (W : X.Opens) (w : IsAffineOpen W)
    (v : DifferentialFrame π W) (j : Exponent B ι b) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
    Hit.test _ _ (D.coordinates h W w v j) =
      Hit.coord d (degree B ι b j + 1) _ v w ((h j).form W w v) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  apply LinearMap.ext
  intro l
  rw [coordinates, Hit.test_map]
  rfl

def Actions.point (W : X.Opens) (w : IsAffineOpen W) (v : DifferentialFrame π W) :
    characteristic P π d W :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  (SymmetricAlgebra.lift (Hit.test L _ (higgs (D.coordinates h W w v)))).comp C.extend

theorem Actions.point_image (W : X.Opens) (w : IsAffineOpen W)
    (v : DifferentialFrame π W) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
    D.point C h W w v = (D.slice C).image
      (fun j => Hit.coord d (degree B ι b j + 1) _ v w ((h j).form W w v)) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  have e : (fun j => Hit.test _ _ (D.coordinates h W w v j)) =
      (fun j => Hit.coord d (degree B ι b j + 1) _ v w ((h j).form W w v)) :=
    funext (D.coordinates_test h W w v)
  rw [point, ← D.tensor_image C, e]
  rfl

theorem Actions.point_at (F : DifferentialAtlas π) (x) :
    D.point C h (F.U x) (F.affine x) (F.frame x) = (D.inFrame C h F).h x :=
  D.point_image C h _ _ _

end Liu1912.Cartan.Based.Principal
