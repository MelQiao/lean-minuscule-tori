module

public import CurveSchemeSmooth
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! For the open cover used in the relative normalization, a rational
function integral over the sections on any nonempty open is regular. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]

theorem integral_on_open (W : Y.Opens) [Nonempty W]
    (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    {z : Y.functionField} (hz : _root_.IsIntegral Γ(Y, W) z) :
    ∃ a : Γ(Y, W), algebraMap Γ(Y, W) Y.functionField a = z := by
  have localRep (x : W) : ∃ S : Y.Opens, x.val ∈ S ∧ S ≤ W ∧ ∃ hη : genericPoint Y ∈ S,
      ∃ a : Γ(Y, S), Y.presheaf.germ S (genericPoint Y) hη a = z := by
    obtain ⟨S, hS, hx, hs⟩ := exists_isAffineOpen_mem_and_subset x.property
    have : Nonempty S := ⟨⟨x.val, hx⟩⟩
    let _ := (Y.presheaf.map (homOfLE hs).op).hom.toAlgebra
    have : IsScalarTower Γ(Y, W) Γ(Y, S) Y.functionField :=
      IsScalarTower.of_algebraMap_eq fun a =>
        (Y.presheaf.germ_res_apply (homOfLE hs) (genericPoint Y)
          ((genericPoint_spec Y).specializes (Set.mem_univ x.val) |>.mem_open S.isOpen hx) a).symm
    have := functionField_isFractionRing_of_isAffineOpen Y S hS
    have := normal_sections hS hn
    exact ⟨S, hx, hs, (genericPoint_spec Y).specializes (Set.mem_univ x.val) |>.mem_open S.isOpen hx,
      IsIntegrallyClosed.isIntegral_iff.mp (hz.tower_top (A := Γ(Y, S)))⟩
  choose S hx hs hη a ha using localRep
  have cover : W ≤ iSup S := fun x h => Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx _⟩
  have glue : TopCat.Presheaf.IsCompatible Y.presheaf S a := by
    intro i j
    apply germ_injective_of_isIntegral Y (genericPoint Y)
      (show genericPoint Y ∈ S i ⊓ S j from ⟨hη i, hη j⟩)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact (ha i).trans (ha j).symm
  obtain ⟨s, he, -⟩ := Y.sheaf.existsUnique_gluing' S W (fun i => homOfLE (hs i)) cover a glue
  refine ⟨s, ?_⟩
  obtain ⟨x⟩ := ‹Nonempty W›
  have e := ha x
  exact (Y.presheaf.germ_res_apply (homOfLE (hs x)) _ (hη x) s).symm.trans
    ((congrArg (Y.presheaf.germ _ _ (hη x)).hom (he x)).trans e)


section
variable (A B L : Type) [CommRing A] [CommRing B] [Field L]
    [Algebra A B] [Algebra B L] [Algebra A L] [IsScalarTower A B L]
    (inj : Function.Injective (algebraMap B L))
    (reg : ∀ {x : L}, _root_.IsIntegral B x → ∃ a, algebraMap B L a = x)

include inj reg in
theorem closure_in_field :
    letI := ((algebraMap B L).comp (integralClosure A B).val.toRingHom).toAlgebra
    IsIntegralClosure (integralClosure A B) A L := by
  let _ := ((algebraMap B L).comp (integralClosure A B).val.toRingHom).toAlgebra
  constructor
  · exact inj.comp Subtype.val_injective
  · intro x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := reg (hx.tower_top (A := B))
      exact ⟨⟨a, (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B L) inj).mp hx⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A B L) inj).mpr a.property

end


end Liu1912.CurveScheme
