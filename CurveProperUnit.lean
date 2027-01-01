module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! A rational function regular at every closed point of an integral
scheme universally closed over a field is zero or a unit everywhere. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] {z : Y.functionField}

/-- On a quasi-compact integral scheme, a single rational function with
regular representatives at all closed points comes from a global section. -/
theorem global_of_regular_closed [CompactSpace Y]
    (h : ∀ y : Y, IsClosed {y} → ∃ b : Y.presheaf.stalk y,
      algebraMap _ Y.functionField b = z) :
    ∃ a : Γ(Y, ⊤), Y.germToFunctionField ⊤ a = z := by
  have localRep (x : Y) : ∃ U : Y.Opens, x ∈ U ∧ ∃ hη : genericPoint Y ∈ U,
      ∃ a : Γ(Y, U), Y.presheaf.germ U (genericPoint Y) hη a = z := by
    obtain ⟨y, hy, hcy⟩ := isClosed_closure.exists_closed_singleton
      (Set.singleton_nonempty x).closure
    obtain ⟨b, hb⟩ := h y hcy
    obtain ⟨U, hyU, a, rfl⟩ := Y.presheaf.exists_germ_eq b
    have : Nonempty U := ⟨⟨y, hyU⟩⟩
    rw [Y.algebraMap_germ_eq_germToFunctionField] at hb
    exact ⟨U, (specializes_iff_mem_closure.mpr hy).mem_open U.isOpen hyU,
      (genericPoint_spec Y).specializes (Set.mem_univ y) |>.mem_open U.isOpen hyU, a, hb⟩
  choose U hU hη a ha using localRep
  have cover : (⊤ : Y.Opens) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, hU x⟩
  have glue : TopCat.Presheaf.IsCompatible Y.presheaf U a := by
    intro i j
    apply germ_injective_of_isIntegral Y (genericPoint Y)
      (show genericPoint Y ∈ U i ⊓ U j from ⟨hη i, hη j⟩)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (ha i).trans (ha j).symm
  obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) cover a glue
  refine ⟨s, ?_⟩
  let η := genericPoint Y
  have e := ha η
  rw [← hs] at e
  exact (Y.presheaf.germ_res_apply (homOfLE le_top) η (hη η) s).symm.trans e

theorem isUnit_of_regular_closed {K : Type} [Field K]
    (π : Y ⟶ Spec (.of K)) [UniversallyClosed π] (hz : z ≠ 0)
    (h : ∀ y : Y, IsClosed {y} → ∃ b : Y.presheaf.stalk y,
      algebraMap _ Y.functionField b = z)
    (y : Y) (b : Y.presheaf.stalk y) (hb : algebraMap _ Y.functionField b = z) :
    IsUnit b := by
  have := compactSpace_of_universallyClosed π
  obtain ⟨a, ha⟩ := global_of_regular_closed h
  have hne : a ≠ 0 := by
    rintro rfl
    exact hz (ha.symm.trans (Y.germToFunctionField ⊤).hom.map_zero)
  have hu : IsUnit a := isUnit_iff_exists_inv.mpr
    ((isField_of_universallyClosed K π).mul_inv_cancel hne)
  have e : b = Y.presheaf.germ ⊤ y (Opens.mem_top y) a := by
    apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
    rw [hb, Y.algebraMap_germ_eq_germToFunctionField, ha]
  exact e.symm ▸ hu.map (Y.presheaf.germ ⊤ y (Opens.mem_top y)).hom

end Liu1912.CurveScheme
