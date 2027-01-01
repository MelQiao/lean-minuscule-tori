module

public import CurveHitAssociatedGlue
public import CurveHitTwistEquiv

/-! The tensor description on the base satisfies the sheaf condition
on the affine differential basis. A single ambient frame can be
used throughout a gluing proof, without entering the restriction maps. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ)
    {U S T W : X.Opens} [Module.Finite ℂ V]
    (v : DifferentialFrame π W) (e : U ≤ W) (hU : IsAffineOpen U)

theorem restrict_frameTwist (f : S ≤ U) (hS : IsAffineOpen S)
    (x : associated δ π σ deck U) :
    restrictTwist δ π σ deck n f (frameTwist δ σ deck n v e hU x) =
      frameTwist δ σ deck n v (f.trans e) hS (restrictAssociated δ π σ deck f x) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  apply compareTwist_injective δ σ deck n v (f.trans e) hS
  rw [compareTwist_res, ← (test V (Line π d n S)).injective.eq_iff, LinearMap.ext_iff]
  intro l
  rw [restrictForm, test_map, compareTwist_frame, compareTwist_frame, restrict_write,
    restrictAssociated_val]

include v e hU in
theorem restrictTwist_self (t : Twist δ π σ deck n U) :
    restrictTwist δ π σ deck n le_rfl t = t := by
  obtain ⟨a, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective t
  rw [restrict_frameTwist δ σ deck n v e hU le_rfl hU, restrictAssociated_self]

include v e hU in
theorem restrictTwist_comp (f : S ≤ U) (k : T ≤ S)
    (hS : IsAffineOpen S) (hT : IsAffineOpen T) (t : Twist δ π σ deck n U) :
    restrictTwist δ π σ deck n k (restrictTwist δ π σ deck n f t) =
      restrictTwist δ π σ deck n (k.trans f) t := by
  obtain ⟨a, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective t
  rw [restrict_frameTwist δ σ deck n v e hU f hS,
    restrict_frameTwist δ σ deck n v (f.trans e) hS k hT,
    restrict_frameTwist δ σ deck n v e hU (k.trans f) hT, restrictAssociated_comp]

include v e hU in
set_option maxHeartbeats 1000000 in
theorem twist_glue [X.IsSeparated] {I : Type} (O : I → X.Opens)
    (le : ∀ i, O i ≤ U) (aff : ∀ i, IsAffineOpen (O i)) (cov : U ≤ ⨆ i, O i)
    (x : ∀ i, Twist δ π σ deck n (O i))
    (agree : ∀ i j, restrictTwist δ π σ deck n (inf_le_left (b := O j)) (x i) =
      restrictTwist δ π σ deck n inf_le_right (x j)) :
    ∃! y : Twist δ π σ deck n U, ∀ i, restrictTwist δ π σ deck n (le i) y = x i := by
  choose a ha using fun i => (frameTwist δ σ deck n v ((le i).trans e) (aff i)).surjective (x i)
  have compat : ∀ i j, restrictAssociated δ π σ deck (inf_le_left (b := O j)) (a i) =
      restrictAssociated δ π σ deck inf_le_right (a j) := by
    intro i j
    have h := agree i j
    have hS := (aff i).inf (aff j)
    rw [← ha i, ← ha j, restrict_frameTwist δ σ deck n v _ _ _ hS,
      restrict_frameTwist δ σ deck n v _ _ _ hS] at h
    exact (frameTwist δ σ deck n v (inf_le_left.trans ((le i).trans e)) hS).injective h
  obtain ⟨b, hb, unique⟩ := associated_glue δ π σ deck O le cov a compat
  refine ⟨frameTwist δ σ deck n v e hU b, ?_, ?_⟩
  · intro i
    rw [restrict_frameTwist δ σ deck n v e hU (le i) (aff i), hb]
    exact ha i
  · intro y hy
    obtain ⟨c, rfl⟩ := (frameTwist δ σ deck n v e hU).surjective y
    apply congrArg (frameTwist δ σ deck n v e hU)
    apply unique
    intro i
    apply (frameTwist δ σ deck n v ((le i).trans e) (aff i)).injective
    rw [← restrict_frameTwist δ σ deck n v e hU (le i) (aff i), hy, ha]

end Liu1912.Cartan.Based.Hit
