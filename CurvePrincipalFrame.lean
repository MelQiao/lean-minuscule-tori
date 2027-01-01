module

public import CurvePrincipalPoint

/-! Compare actual Lie polynomials in any two differential
frames. Even the discriminant order is independent of the atlas.
The reverse equivalence of characteristics is optional. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra
open AlgebraicGeometry CategoryTheory CurveScheme PairGlue TensorProduct
open DifferentialAtlas IsLocalRing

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
    {F : DifferentialAtlas π}
    (h : D.Hitchin π d σ deck)

def Actions.equiv [CompactSpace X] [X.IsSeparated] [Finite P.weylGroup]
    (hk : (D.slice C).IsKostant) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π) :
    D.Hitchin π d σ deck ≃ Section η π d σ deck F :=
  (Hit.gradedEquiv (fun j => ↥(pieces B ι b j)) (degree B ι b) D.onPiece π d σ deck F).trans
    ((D.slice C).sectionEquiv hk π d σ deck F)

theorem Actions.equiv_apply [CompactSpace X] [X.IsSeparated] [Finite P.weylGroup]
    (hk : (D.slice C).IsKostant) (F : DifferentialAtlas π) :
    D.equiv C hk π d σ deck F h = D.inFrame C h F := rfl

variable {U W S : X.Opens} (v : DifferentialFrame π U) (w : DifferentialFrame π W)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W)

theorem Actions.transition (e : S ≤ U) (f : S ≤ W) (hS : IsAffineOpen S)
    (u : Γ(X, S)ˣ) (hu : DifferentialAtlas.read w f u.val = DifferentialAtlas.read v e 1)
    (n : ℕ) (p : weylRing P) (hp : Degree n p.val) :
    DifferentialAtlas.res (d.preimage_mono f) (D.point C h W hW w p) =
      (d.app S u.val) ^ n * DifferentialAtlas.res (d.preimage_mono e) (D.point C h U hU v p) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  rw [D.point_image, D.point_image]
  change Hit.restrictAlg π d f _ = _ * Hit.restrictAlg π d e _
  rw [Kostant.Slice.image_map _ _ (Hit.restrictAlg π d e)]
  apply (D.slice C).weighted _ _ (Hit.restrictAlg π d f) _ _ p hp
  intro j
  exact (Hit.overlap_iff (degree B ι b j + 1) d v w hU hW _ _ e f hS u hu).mp
    ((h j).agree U hU v W hW w S hS e f)

set_option backward.isDefEq.respectTransparency false in
theorem Actions.order (z : Z) (hz : d z ∈ U) (hw : d z ∈ W)
    (n : ℕ) (p : weylRing P) (hp : Degree n p.val) (m : ℕ) :
    Z.presheaf.germ (d ⁻¹ᵁ U) z hz (D.point C h U hU v p) ∈
        maximalIdeal (Z.presheaf.stalk z) ^ m ↔
      Z.presheaf.germ (d ⁻¹ᵁ W) z hw (D.point C h W hW w p) ∈
        maximalIdeal (Z.presheaf.stalk z) ^ m := by
  obtain ⟨T, hT, hzT, sub⟩ := exists_isAffineOpen_mem_and_subset
    (x := d z) (U := U ⊓ W) ⟨hz, hw⟩
  let e := sub.trans inf_le_left
  let f := sub.trans inf_le_right
  obtain ⟨u, hu, _⟩ := Hit.ratio_on v w e f hT
  have E := D.transition C h v w hU hW e f hT u hu n p hp
  have hz' : z ∈ d ⁻¹ᵁ T := hzT
  let q := Z.presheaf.germ (d ⁻¹ᵁ T) z hz'
  have eq := congrArg (fun t => q t) E
  dsimp only [q, DifferentialAtlas.res] at eq
  rw [TopCat.Presheaf.germ_res_apply, map_mul, TopCat.Presheaf.germ_res_apply] at eq
  rw [eq]
  have H : IsUnit (q (d.app T u.val ^ n)) :=
    ((u.isUnit.map (d.app T).hom).pow n).map q.hom
  exact (Ideal.unit_mul_mem_iff_mem _ H).symm

end Liu1912.Cartan.Based.Principal
