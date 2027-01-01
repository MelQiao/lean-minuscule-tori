module

public import CurveGenericFibre
public import CurveSchemeAction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Liu v3, Construction 19.3(1), p. 371. Recover the generic Galois group
from an auxiliary affine open in the étale locus and one simply transitive
closed fibre there. Other affine opens may contain branch points. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) {U : X.Opens}

theorem deck_scalar (U : X.Opens) :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    SMulCommClass G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have comp (g : G) :
      (deckMap ρ (stable_preimage ρ f hf U) g).comp (f.app U).hom = (f.app U).hom := by
    have agree (k : Y ⟶ X) (hk : k = f) (e : f ⁻¹ᵁ U ≤ k ⁻¹ᵁ U) :
        k.appLE U (f ⁻¹ᵁ U) e = f.appLE U (f ⁻¹ᵁ U) le_rfl := by
      subst k
      rfl
    unfold deckMap
    rw [← CommRingCat.hom_comp, f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg CommRingCat.Hom.hom (agree _ (hf g) _)
  constructor
  intro g a b
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
  exact congrArg (· * (g • b)) (DFunLike.congr_fun (comp g⁻¹) a)

variable [IsAffineHom f] (hU : IsAffineOpen U) (y : Y) (hy : f y ∈ U)
  (tor : ∀ z : Y, f z = f y → ∃! g : G, (ρ g).asIso.hom y = z)

include tor in
/-- The orbit of a geometric point becomes exactly the orbit of its prime,
including the direction of the deck transformation. -/
theorem deck_prime_orbit :
    letI := (f.app U).hom.toAlgebra
    letI := deckAction ρ (stable_preimage ρ f hf U)
    letI := deck_scalar ρ f hf U
    Function.Bijective (fun g : G => g • primeAbove f hU ⟨f y, hy⟩ ⟨y, rfl⟩) := by
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : SMulCommClass G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := deck_scalar ρ f hf U
  let x : U := ⟨f y, hy⟩
  let act (g : G) : {z : Y // f z = (x : X)} :=
    ⟨(ρ g).asIso.hom y, by rw [← Scheme.Hom.comp_apply, hf]⟩
  have bij : Function.Bijective act := by
    apply (Function.bijective_iff_existsUnique act).mpr
    intro z
    obtain ⟨g, hg, unique⟩ := tor z.val z.property
    exact ⟨g, Subtype.ext hg, fun k hk => unique k (congrArg Subtype.val hk)⟩
  have move : (fun g : G => g • primeAbove f hU x ⟨y, rfl⟩) = primeAbove f hU x ∘ act := by
    funext g
    exact Subtype.ext (deck_prime ρ (stable_preimage ρ f hf U) (hU.preimage f) g ⟨y, hy⟩)
  exact move.symm ▸ (primeAbove_bijective f hU x).comp bij

include hU in
theorem unramified_sections [Etale (f ∣_ U)] :
    letI := (f.app U).hom.toAlgebra
    Algebra.FormallyUnramified Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
  let _ := (f.app U).hom.toAlgebra
  have : IsAffine U.toScheme := hU
  have localProp : @sourceAffineLocally RingHom.FormallyUnramified _ _ (f ∣_ U) hU :=
    fun V => (f ∣_ U).formallyUnramified_appLE (isAffineOpen_top _) V.property le_top
  have h := (sourceAffineLocally_morphismRestrict RingHom.FormallyUnramified f U hU).mp
    localProp ⟨_, hU.preimage f⟩ le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

omit [IsAffineHom f] in
include hf hU hy tor in
/-- The auxiliary open U is in the étale locus. Simple transitivity is
only used on the fibre of f over f(y). The conclusion concerns the
function fields and is independent of the auxiliary open. -/
theorem galois_generic_of_torsor [Finite G]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Etale (f ∣_ U)]
    (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (hdim : topologicalKrullDim X ≤ 1)
    (hnX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (hx : IsClosed {f y}) :
    letI := (genericPull f).toAlgebra
    letI := fieldAction ρ
    IsGaloisGroup G X.functionField Y.functionField := by
  let _ := (genericPull f).toAlgebra
  let _ := fieldAction ρ
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := nonempty_preimage f U
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := by
    let _ := (constants π U).toAlgebra
    let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
    have := LocallyOfFiniteType.isLocallyNoetherian π
    have := dedekind_sections hU hdim hnX
    have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
    have : Algebra.FiniteType ℂ Γ(Y, f ⁻¹ᵁ U) := finiteType_sections (f ≫ π) (hU.preimage f)
    have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
    have : SMulCommClass G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := deck_scalar ρ f hf U
    let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
    have : p.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨f y, hy⟩ hx
    let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := primeAbove f hU ⟨f y, hy⟩ ⟨y, rfl⟩
    exact Curve.galois_of_torsor_fibre G p c (deck_prime_orbit ρ f hf hU y hy tor)
      (Algebra.formallyUnramified_iff_forall.mp (unramified_sections f hU) ⟨c.val, c.property.1⟩)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := functionField_isFractionRing_of_isAffineOpen Y _ (hU.preimage f)
  let _ := ((Y.germToFunctionField _).hom.comp (f.app U).hom).toAlgebra
  have : IsScalarTower Γ(X, U) Γ(Y, f ⁻¹ᵁ U) Y.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, U) X.functionField Y.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    have h := genericPull_apply f (U := U) (V := f ⁻¹ᵁ U) le_rfl a
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  have : SMulDistribClass G Γ(Y, f ⁻¹ᵁ U) Y.functionField := by
    constructor
    intro g b x
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', deck_generic ρ (stable_preimage ρ f hf U)]
  exact IsGaloisGroup.to_isFractionRing G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) _ _

end Liu1912.CurveScheme
