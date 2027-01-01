module

public import CurvePrincipalFrame

/-! The condition of Set-up 19.1(c)(iv) stated intrinsically on the
diagram curve, using the Lie element in every local frame. The first
equivalence only uses transition laws. The second uses étale descent. -/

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
    [Fintype R]

def Actions.Diamond : Prop :=
  ∀ (z : Z), IsClosed {d z} → ∀ (W : X.Opens) (hW : IsAffineOpen W)
    (v : DifferentialFrame π W) (hz : d z ∈ W),
    Z.presheaf.germ (d ⁻¹ᵁ W) z hz (D.point C h W hW v (weylDisc P)) ∉
      maximalIdeal (Z.presheaf.stalk z) ^ 2

theorem Actions.diamond_on (F : DifferentialAtlas π) :
    D.Diamond C h ↔ (D.slice C).HitDiamond (fun j => (h j).atlas F) := by
  constructor
  · intro hd x z e
    have hz := hd z (by rw [e]; exact x.property) _ (F.affine x) (F.frame x)
      (by rw [e]; exact F.mem x)
    rw [D.point_at] at hz
    exact hz
  · intro hd z hc W hW v hz
    let x : ClosedPoint X := ⟨d z, hc⟩
    have e := D.order C h v (F.frame x) hW (F.affine x) z hz (F.mem x) _
      (weylDisc P) weylDisc_homogeneous 2
    rw [D.point_at] at e
    exact fun hm => hd x z rfl (e.mp hm)

variable [AlgebraicGeometry.Surjective d] [Etale d]

theorem Actions.simple (hd : D.Diamond C h) (F : DifferentialAtlas π) :
    (D.inFrame C h F).simple :=
  (D.slice C).hit_simple _ ((D.diamond_on C h F).mp hd)

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsFinite d]
    (disc : Discriminant (D.inFrame C h F))

include disc in
theorem Actions.on_base : D.Diamond C h ↔
    ∀ x, X.presheaf.germ (F.U x) x.val (F.mem x) (disc.coeff x) ∉
      maximalIdeal (X.presheaf.stalk x.val) ^ 2 :=
  (D.diamond_on C h F).trans ((D.slice C).diamond_iff _ disc)

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsFinite d]
    [AlgebraicGeometry.Surjective d] in
theorem Actions.base_order (z : Z) (x : ClosedPoint X) (e : d z = x.val)
    (W : X.Opens) (hW : IsAffineOpen W) (v : DifferentialFrame π W) (hz : d z ∈ W)
    (m : ℕ) :
    Z.presheaf.germ (d ⁻¹ᵁ W) z hz (D.point C h W hW v (weylDisc P)) ∈
        maximalIdeal (Z.presheaf.stalk z) ^ m ↔
      X.presheaf.germ (F.U x) x.val (F.mem x) (disc.coeff x) ∈
        maximalIdeal (X.presheaf.stalk x.val) ^ m := by
  have eq := D.order C h v (F.frame x) hW (F.affine x) z hz (by rw [e]; exact F.mem x) _
    (weylDisc P) weylDisc_homogeneous m
  rw [D.point_at] at eq
  exact eq.trans ((D.slice C).disc_germ _ disc x _ (F.mem x) z e m)

theorem Actions.regular (z : Z) (x : ClosedPoint X) (e : d z = x.val)
    (W : X.Opens) (hW : IsAffineOpen W) (v : DifferentialFrame π W) (hz : d z ∈ W) :
    x.val ∈ disc.regular ↔
      IsUnit (Z.presheaf.germ (d ⁻¹ᵁ W) z hz (D.point C h W hW v (weylDisc P))) := by
  have eq := D.base_order C h disc z x e W hW v hz 1
  simp only [pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at eq
  rw [disc.regular_iff x (F.mem x)]
  exact not_iff_not.mp eq.symm

end Liu1912.Cartan.Based.Principal
