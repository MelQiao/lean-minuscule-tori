module

public import CurvePairAction

/-! The glued chart algebra really is the ring of sections over the
whole inverse image. Recover the auxiliary map, transition maps and
the semilinear pullbacks by functoriality of Spec. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits Opposite

variable {X Z : Scheme.{0}} {I : Type} {O : I → X.Opens} {d : Z ⟶ X}
    (D : Data O d) [IsAffineHom d] (cov : ∀ x : X, ∃ i, x ∈ O i)

namespace Data

def chartIso (i : Chart O) : Spec Γ(D.total cov, D.proj cov ⁻¹ᵁ i.S) ≅ Spec (D.B i) :=
  IsOpenImmersion.isoOfRangeEq (D.aff cov i).fromSpec (D.incl cov i)
    (by rw [IsAffineOpen.range_fromSpec, ← Scheme.Hom.coe_opensRange, D.preimage cov i])

def coord (i : Chart O) : D.B i ⟶ Γ(D.total cov, D.proj cov ⁻¹ᵁ i.S) :=
  Spec.preimage (D.chartIso cov i).hom

instance coordIso (i : Chart O) : IsIso (D.coord cov i) := by
  rw [← isIso_op_iff]
  have : IsIso (Scheme.Spec.map (D.coord cov i).op) := by
    change IsIso (Spec.map (D.coord cov i))
    rw [coord, Spec.map_preimage]
    infer_instance
  exact isIso_of_reflects_iso _ Scheme.Spec

theorem coord_spec (i : Chart O) :
    Spec.map (D.coord cov i) ≫ D.incl cov i = (D.aff cov i).fromSpec := by
  rw [coord, Spec.map_preimage]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem incl_res {i k : Chart O} (f : i ⟶ k) :
    Spec.map (D.r f) ≫ D.incl cov k = D.incl cov i :=
  colimit.w (D.glue cov).functor f

theorem coord_res {i k : Chart O} (f : i ⟶ k) :
    D.r f ≫ D.coord cov i = D.coord cov k ≫
      (D.total cov).presheaf.map (homOfLE ((D.proj cov).preimage_mono (Chart.sub f))).op := by
  apply Spec.map_injective
  rw [← cancel_mono (D.incl cov k), Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, D.incl_res, D.coord_spec, D.coord_spec,
    (D.aff cov k).map_fromSpec (D.aff cov i)]

theorem over_open (S : X.Opens) :
    D.proj cov ⁻¹ᵁ S ≤ D.aux cov ⁻¹ᵁ d ⁻¹ᵁ S := by
  rw [← Scheme.Hom.comp_preimage, D.aux_base]

theorem coord_aux (i : Chart O) :
    D.j i ≫ D.coord cov i = (D.aux cov).appLE _ _ (D.over_open cov i.S) := by
  apply Spec.map_injective
  rw [← cancel_mono (i.aff.preimage d).fromSpec, Spec.map_comp, Category.assoc,
    ← D.incl_aux, ← Category.assoc, D.coord_spec,
    IsAffineOpen.SpecMap_appLE_fromSpec _ (i.aff.preimage d) (D.aff cov i)]

end Data

variable {D} {G : Type} [Group G] {σ : G →* Aut Z}
    {deck : ∀ g, (σ g).asIso.hom ≫ d = d} (A : Deck D σ deck)

theorem Deck.coord_action (i : Chart O) (g : G) :
    A.a i g ≫ D.coord cov i =
      D.coord cov i ≫ (A.action cov g).asIso.hom.appLE _ _
        (stable _ (A.over cov) i.S g) := by
  apply Spec.map_injective
  rw [← cancel_mono (D.incl cov i), Spec.map_comp, Spec.map_comp, Category.assoc,
    Category.assoc, ← A.incl_action, ← Category.assoc, D.coord_spec,
    IsAffineOpen.SpecMap_appLE_fromSpec _ (D.aff cov i) (D.aff cov i)]

end Liu1912.Cartan.Based.PairGlue
