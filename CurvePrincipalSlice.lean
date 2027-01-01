module

public import CurvePrincipalPieces
public import CurveKostantGlue

/-! Instantiate the evaluation of f₋ + h from a Lie algebra basis
and adjoint and pinned actions. The inclusions are the submodule
inclusions of Definition 14.1, not additional input maps. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {r : ℕ} {ι : Fin r ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin r) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))

def Actions.slice : Kostant.Slice η Ad.range (cartan B ι b)
    (degree B ι b) D.onPiece where
  C := C
  f := lowering b
  inc j := (pieces B ι b j).subtype
  ρ := Ad.rangeRestrict.comp D.cochar
  low z := by
    change Ad (D.cochar z) (lowering b) = _
    rw [lowering, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => D.neg z i
  high z j v := D.scaling j v z
  act := D.act
  normalizes := by
    rintro a _ ⟨q, rfl⟩
    exact ⟨Ad (D.outer a q), ⟨_, rfl⟩, LinearMap.ext (D.commute a q)⟩
  cartan a := cartan_move B ι b pin a (D.act a) (D.lie a) (D.upper a) (D.lower a)
  fixed a := lower_fixed B ι b pin a _ (D.lower a)
  stable _ _ _ := rfl

theorem Actions.slice_formula {U : Type} [CommRing U] [Algebra ℂ U]
    (x : Kostant.Tuple (fun j => ↥(pieces B ι b j)) U) (l : Module.Dual ℂ L) :
    (D.slice C).liePoint x (SymmetricAlgebra.ι ℂ _ l) =
      algebraMap ℂ U (l (∑ i, b.f i)) + ∑ j, x j (l.comp (pieces B ι b j).subtype) :=
  (D.slice C).lie_linear x l

end Liu1912.Cartan.Based.Principal
