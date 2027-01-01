module

public import CurvePairGlue

/-! Glue a family of affine algebras over an auxiliary affine morphism.
No global covering or group action on the glued space is an input. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits Opposite

variable {X Z : Scheme.{0}} {I : Type} (O : I → X.Opens) (d : Z ⟶ X)

structure Data where
  B : Chart O → CommRingCat.{0}
  j : ∀ i, Γ(Z, d ⁻¹ᵁ i.S) ⟶ B i
  r : ∀ {i j : Chart O}, (i ⟶ j) → (B j ⟶ B i)
  r_id : ∀ i, r (𝟙 i) = 𝟙 _
  r_comp : ∀ {i j k : Chart O} (f : i ⟶ j) (g : j ⟶ k), r (f ≫ g) = r g ≫ r f
  square : ∀ {i k : Chart O} (f : i ⟶ k), IsPushout (auxRes d f) (j k) (j i) (r f)

namespace Data
variable {O d} (D : Data O d)

def diagram : Chart O ⥤ Scheme.{0} where
  obj i := Spec (D.B i)
  map f := Spec.map (D.r f)
  map_id i := by rw [D.r_id, Spec.map_id]
  map_comp f g := by rw [D.r_comp, Spec.map_comp]

variable [IsAffineHom d]

theorem squareBase {i k : Chart O} (f : i ⟶ k) :
    IsPushout (res f) (d.app k.S ≫ D.j k) (d.app i.S ≫ D.j i) (D.r f) :=
  (auxPushout d f).paste_vert (D.square f)

variable (cov : ∀ x : X, ∃ i, x ∈ O i)

def glue (cov : ∀ x : X, ∃ i, x ∈ O i) : (atlas cov).RelativeGluingData where
  functor := D.diagram
  natTrans :=
    { app i := Spec.map (d.app i.S ≫ D.j i)
      naturality := fun _ _ f => (isPullback_SpecMap_of_isPushout _ _ _ _ (D.squareBase f)).w.symm }
  equifibered := fun _ _ f => (isPullback_SpecMap_of_isPushout _ _ _ _ (D.squareBase f)).flip

abbrev total (cov : ∀ x : X, ∃ i, x ∈ O i) := (D.glue cov).glued

instance glueDirected : ((D.glue cov).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def incl (i : Chart O) : Spec (D.B i) ⟶ D.total cov :=
  colimit.ι (D.glue cov).functor i

instance inclOpen (i : Chart O) : IsOpenImmersion (D.incl cov i) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (D.glue cov).functor i))

def proj : D.total cov ⟶ X := (D.glue cov).toBase

theorem incl_proj (i : Chart O) :
    D.incl cov i ≫ D.proj cov = Spec.map (d.app i.S ≫ D.j i) ≫ i.aff.fromSpec :=
  (D.glue cov).ι_toBase i

theorem preimage (i : Chart O) :
    D.proj cov ⁻¹ᵁ i.S = (D.incl cov i).opensRange := by
  rw [← i.aff.opensRange_fromSpec]
  exact (D.glue cov).toBase_preimage_eq_opensRange_ι i

theorem aff (i : Chart O) : IsAffineOpen (D.proj cov ⁻¹ᵁ i.S) := by
  rw [D.preimage cov i]
  exact isAffineOpen_opensRange _

instance projAffine : IsAffineHom (D.proj cov) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨i, hi, _⟩ := chart_nhds cov (TopologicalSpace.Opens.mem_top x)
  exact ⟨i.S, hi, i.aff, D.aff cov i⟩

def aux : D.total cov ⟶ Z :=
  colimit.desc (D.glue cov).functor
    { pt := Z
      ι.app i := Spec.map (D.j i) ≫ (i.aff.preimage d).fromSpec
      ι.naturality := by
        intro i k f
        change Spec.map (D.r f) ≫ Spec.map (D.j k) ≫ (k.aff.preimage d).fromSpec =
          (Spec.map (D.j i) ≫ (i.aff.preimage d).fromSpec) ≫ 𝟙 _
        rw [Category.comp_id, ← Spec.map_comp_assoc, ← (D.square f).w, Spec.map_comp,
          Category.assoc]
        unfold auxRes
        rw [(k.aff.preimage d).map_fromSpec (i.aff.preimage d)] }

theorem incl_aux (i : Chart O) :
    D.incl cov i ≫ D.aux cov = Spec.map (D.j i) ≫ (i.aff.preimage d).fromSpec :=
  colimit.ι_desc (F := (D.glue cov).functor) _ i

theorem ext {T : Scheme.{0}} {f g : D.total cov ⟶ T}
    (h : ∀ i : Chart O, D.incl cov i ≫ f = D.incl cov i ≫ g) : f = g :=
  colimit.hom_ext (F := (D.glue cov).functor) h

theorem aux_base : D.aux cov ≫ d = D.proj cov := by
  apply D.ext cov
  intro i
  rw [← Category.assoc, D.incl_aux, D.incl_proj, Spec.map_comp, Category.assoc,
    Category.assoc, (auxSquare d i).w]

end Data
end Liu1912.Cartan.Based.PairGlue
