module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.CategoryTheory.Endomorphism

/-! Affine charts carrying a choice of frame. Distinct frames over
the same open give isomorphic objects of the indexing preorder. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits Opposite

variable {X Z : Scheme.{0}} {I : Type} (O : I → X.Opens)

structure Chart where
  src : I
  S : X.Opens
  aff : IsAffineOpen S
  le : S ≤ O src

instance chartPreorder : Preorder (Chart O) := Preorder.lift Chart.S

variable {O}

theorem Chart.sub {i j : Chart O} (f : i ⟶ j) : i.S ≤ j.S := f.le

def res {i j : Chart O} (f : i ⟶ j) : Γ(X, j.S) ⟶ Γ(X, i.S) :=
  X.presheaf.map (homOfLE (Chart.sub f)).op

theorem chart_nhds (cov : ∀ x : X, ∃ i, x ∈ O i) {x : X} {U : X.Opens} (h : x ∈ U) :
    ∃ i : Chart O, x ∈ i.S ∧ i.S ≤ U := by
  obtain ⟨i, hi⟩ := cov x
  obtain ⟨S, hS, hxS, e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens (show x ∈ U ⊓ O i from ⟨h, hi⟩)
  exact ⟨⟨i, S, hS, e.trans inf_le_right⟩, hxS, e.trans inf_le_left⟩

variable (cov : ∀ x : X, ∃ i, x ∈ O i)

abbrev atlas (cov : ∀ x : X, ∃ i, x ∈ O i) : X.OpenCover where
  I₀ := Chart O
  X i := Spec Γ(X, i.S)
  f i := i.aff.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstanceAs (IsOpenImmersion i.aff.fromSpec)⟩
    obtain ⟨i, hi, _⟩ := chart_nhds cov (TopologicalSpace.Opens.mem_top x)
    exact ⟨i, i.aff.range_fromSpec.symm ▸ hi⟩

set_option backward.isDefEq.respectTransparency false in
instance atlasDirected : (atlas cov).LocallyDirected where
  trans f := Spec.map (res f)
  w {i j} f := j.aff.map_fromSpec i.aff _
  trans_id i := by
    change Spec.map (X.presheaf.map (𝟙 _)) = _
    rw [X.presheaf.map_id, Spec.map_id]
  trans_comp {i j k} f g := by
    unfold res
    rw [← Spec.map_comp, ← Functor.map_comp]
    rfl
  directed {i j} x := by
    let a := (pullback.fst i.aff.fromSpec j.aff.fromSpec ≫ i.aff.fromSpec) x
    have ai : a ∈ (i.S : Set X) := by rw [← i.aff.range_fromSpec]; exact ⟨_, rfl⟩
    have aj : a ∈ (j.S : Set X) := by
      rw [← j.aff.range_fromSpec]
      unfold a
      rw [pullback.condition]
      exact ⟨_, rfl⟩
    obtain ⟨k, hk, e⟩ := chart_nhds cov (show a ∈ i.S ⊓ j.S from ⟨ai, aj⟩)
    obtain ⟨y, hy⟩ : a ∈ Set.range k.aff.fromSpec := by rw [k.aff.range_fromSpec]; exact hk
    refine ⟨k, homOfLE (show k ≤ i from e.trans inf_le_left),
      homOfLE (show k ≤ j from e.trans inf_le_right), y, ?_⟩
    apply (pullback.fst i.aff.fromSpec j.aff.fromSpec ≫ i.aff.fromSpec).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    unfold res
    rw [i.aff.map_fromSpec k.aff]
    exact hy
  property_trans {i j} f := by
    have : IsOpenImmersion (Spec.map (res f) ≫ j.aff.fromSpec) := by
      rw [show Spec.map (res f) ≫ j.aff.fromSpec = i.aff.fromSpec from j.aff.map_fromSpec i.aff _]
      infer_instance
    exact IsOpenImmersion.of_comp _ j.aff.fromSpec

variable (d : Z ⟶ X)

def auxRes {i j : Chart O} (f : i ⟶ j) :
    Γ(Z, d ⁻¹ᵁ j.S) ⟶ Γ(Z, d ⁻¹ᵁ i.S) :=
  Z.presheaf.map (homOfLE (d.preimage_mono (Chart.sub f))).op

variable [IsAffineHom d]

theorem auxSquare (i : Chart O) :
    IsPullback (Spec.map (d.app i.S)) (i.aff.preimage d).fromSpec i.aff.fromSpec d := by
  apply IsOpenImmersion.isPullback
  · rw [Scheme.Hom.app_eq_appLE]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec d i.aff (i.aff.preimage d) le_rfl).symm
  · simp

theorem auxPullback {i j : Chart O} (f : i ⟶ j) :
    IsPullback (Spec.map (d.app i.S)) (Spec.map (auxRes d f))
      (Spec.map (res f)) (Spec.map (d.app j.S)) := by
  refine IsPullback.of_bot ?_ ?_ (auxSquare d j)
  · unfold auxRes res
    rw [(j.aff.preimage d).map_fromSpec (i.aff.preimage d), j.aff.map_fromSpec i.aff]
    exact auxSquare d i
  · rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (d.naturality _)

theorem auxPushout {i j : Chart O} (f : i ⟶ j) :
    IsPushout (res f) (d.app j.S) (d.app i.S) (auxRes d f) := by
  have t : IsPullback (d.app i.S).op (auxRes d f).op (res f).op (d.app j.S).op :=
    IsPullback.of_map_of_faithful Scheme.Spec (auxPullback d f)
  exact t.unop.flip

end Liu1912.Cartan.Based.PairGlue
