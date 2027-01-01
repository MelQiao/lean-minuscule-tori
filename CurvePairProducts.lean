module

public import CurvePairLinear
public import CurvePairFinite

/-! Relate categorical pushouts to the pair condition, and establish
finiteness before restricting to the regular locus. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

theorem pairAlgebra_iff {R A C B : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing B]
    [Algebra R C] (h : R →+* A) (j : A →+* B) (t : C →+* B)
    (e : ∀ b : R, t (algebraMap R C b) = j (h b)) :
    PairAlgebra h j t e ↔ IsPushout (CommRingCat.ofHom h)
      (CommRingCat.ofHom (algebraMap R C)) (CommRingCat.ofHom j) (CommRingCat.ofHom t) := by
  let _ := h.toAlgebra
  let _ := j.toAlgebra
  let _ := t.toAlgebra
  let _ := (j.comp h).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq (fun b => (e b).symm)
  exact (CommRingCat.isPushout_iff_isPushout (R := R) (S := C) (R' := A) (S' := B)).symm

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
    {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {D : Data O d} {A : Deck D (σ.comp (Based.diagram η)) (fun g => deck (Based.diagram η g))}
    (C : Coordinates η π deck A)

theorem Coordinates.pushout (i : Chart O) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
    PairAlgebra (C.h i).toRingHom (D.j i).hom (C.t i).hom (C.onWeyl i) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ i.S)).toAlgebra
  exact (pairAlgebra_iff _ _ _ _).mpr (C.product i)

variable (cov : ∀ x : X, ∃ i, x ∈ O i) [Module.Finite ℂ M]

include C in
set_option backward.isDefEq.respectTransparency false in
theorem Coordinates.finite [Finite P.weylGroup] [AlgebraicGeometry.IsFinite d] :
    AlgebraicGeometry.IsFinite (D.proj cov) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @AlgebraicGeometry.IsFinite)
    (f := D.proj cov) (atlas cov) ?_
  intro i
  have := weyl_finite P
  have fin := PairAlgebra.finite _ _ _ _ (C.pushout i)
  have h : AlgebraicGeometry.IsFinite ((D.glue cov).natTrans.app i) :=
    (AlgebraicGeometry.IsFinite.SpecMap_iff _).mpr (fin.comp (d.finite_app _ i.aff))
  let sq := ((D.glue cov).isPullback_natTrans_ι_toBase i).flip
  change AlgebraicGeometry.IsFinite (Limits.pullback.snd (D.glue cov).toBase ((atlas cov).f i))
  rw [← sq.isoPullback_inv_snd]
  infer_instance

include C in
theorem Coordinates.finite_open [Finite P.weylGroup] [AlgebraicGeometry.IsFinite d] (U : X.Opens) :
    AlgebraicGeometry.IsFinite (D.p cov U) := by
  have := C.finite cov
  exact inferInstanceAs (AlgebraicGeometry.IsFinite (D.proj cov ∣_ U))

end Liu1912.Cartan.Based.PairGlue
