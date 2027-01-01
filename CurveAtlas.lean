module

public import CurveCartanRead
public import CurveRootVanish
public import CurveOpenModel

/-! A discriminant in the frame at x generates the ideal of x at a
branch and is a unit elsewhere. Transitions are tested on the regular
open, before taking any smooth proper model. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme
open CurveGlobal

variable {X Y V A : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}

section
variable (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f]

theorem image_closed (y : Y) (hy : IsClosed {y}) : IsClosed {f y} := by
  simpa only [Set.image_singleton] using f.isClosedMap _ hy

theorem fibre_closed (y : Y) (hx : IsClosed {f y}) : IsClosed {y} :=
  isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr (show y ∈ f ⁻¹' {f y} from rfl))
    (f.isDiscrete_preimage_singleton (f y)) (hx.preimage f.continuous)
end

structure Atlas (q : V ⟶ X) (τ : G →* Aut V) (U : X.Opens) (d : D) {R : Type} (α : R → P)
    where
  frame : ∀ x : X, IsClosed {x} → Frame q τ D P x
  transition : ∀ x hx x' hx', (frame x hx).overlap α (frame x' hx')
  regular : ∀ x hx, x ∈ U → IsUnit ((frame x hx).base d)
  simple : ∀ x hx, x ∉ U →
    Ideal.span {(frame x hx).base d} = IsLocalRing.maximalIdeal (X.presheaf.stalk x)

variable {R : Type} {α : R → P} {d : D} {U : X.Opens} (L : Atlas q τ U d α)
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1)

include π hdim L in
theorem Atlas.parameter (x : X) (hx : IsClosed {x}) (hu : x ∉ U) :
    Irreducible (algebraMap (X.presheaf.stalk x) (completedAt x) ((L.frame x hx).base d)) :=
  parameter_of_stalk π hdim x hx _ (L.simple x hx hu)

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]

include π hdim L in
omit [AlgebraicGeometry.IsFinite f] in
theorem Atlas.pulled_zero (y : Y) (hx : IsClosed {f y}) (hu : f y ∉ U) :
    let b := pointPull f (y := y) rfl ((L.frame (f y) hx).base d)
    b ≠ 0 ∧ ¬ IsUnit b := by
  let t := (L.frame (f y) hx).base d
  have par := L.parameter π hdim (f y) hx hu
  have ht : t ≠ 0 := fun h => par.ne_zero ((congrArg
    (algebraMap (X.presheaf.stalk (f y)) (completedAt (f y))) h).trans (map_zero _))
  have hnu : ¬ IsUnit t := fun h => par.not_isUnit (h.map _)
  have := local_pointPull f (y := y) rfl
  refine ⟨fun h => ?_, fun h => hnu ((isUnit_map_iff _ _).mp h)⟩
  apply ht
  apply IsFractionRing.injective (X.presheaf.stalk (f y)) X.functionField
  apply (genericPull f).injective
  rw [genericPull_point f (y := y) rfl, h, map_zero, map_zero, map_zero]

end Liu1912.Cartan
