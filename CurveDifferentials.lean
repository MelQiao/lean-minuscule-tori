module

public import CurveCanonicalForms
public import CurveZeroPower

/-! Regular differentials described by their actual Kähler classes
on an affine open cover. We use geometric genus in the form
dim H⁰(C, Ω¹) ≥ 2. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function AlgebraicGeometry CategoryTheory CurveScheme

variable {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))

set_option backward.isDefEq.respectTransparency false in
theorem restrict_constants {U S : X.Opens} (e : S ≤ U) (z : ℂ) :
    X.presheaf.map (homOfLE e).op (constants π U z) = constants π S z := by
  change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appLE ⊤ U (by simp) ≫
    X.presheaf.map (homOfLE e).op) z = _
  rw [Scheme.Hom.appLE_map]
  rfl

structure DifferentialAtlas where
  U : {x : X // IsClosed {x}} → X.Opens
  mem : ∀ x, x.val ∈ U x
  affine : ∀ x, IsAffineOpen (U x)
  frame : ∀ x, DifferentialFrame π (U x)

variable {π} (F : DifferentialAtlas π)

abbrev DifferentialAtlas.Sections := ∀ x : {x : X // IsClosed {x}}, Γ(X, F.U x)

def DifferentialAtlas.agree (a : F.Sections) : Prop :=
  ∀ x y,
    let S := F.U x ⊓ F.U y
    letI := (constants π S).toAlgebra
    X.presheaf.map (homOfLE (inf_le_left (b := F.U y))).op (a x) •
      KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE (inf_le_left (b := F.U y))).op (F.frame x).z) =
    X.presheaf.map (homOfLE (inf_le_right (a := F.U x))).op (a y) •
      KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE (inf_le_right (a := F.U x))).op (F.frame y).z)

def DifferentialAtlas.forms :
  letI : ∀ x : {x : X // IsClosed {x}}, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  Submodule ℂ F.Sections := by
  letI : ∀ x : {x : X // IsClosed {x}}, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  refine { carrier := {a | F.agree a}, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb x y
    have e := (show F.agree a from ha) x y
    have e' := (show F.agree b from hb) x y
    dsimp only at e e' ⊢
    simp only [Pi.add_apply, map_add, add_smul, e, e']
  · intro x y
    simp
  · intro z a ha x y
    have he := (show F.agree a from ha) x y
    dsimp only at he ⊢
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
      restrict_constants, mul_smul, he]

def DifferentialAtlas.genus : ℕ :=
  letI : ∀ x : {x : X // IsClosed {x}}, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  Module.finrank ℂ F.forms


/- At any prescribed closed point there is a nonzero regular
differential vanishing there. -/
set_option maxHeartbeats 950000 in
theorem DifferentialAtlas.vanishing [LocallyOfFiniteType π] [AlgebraicGeometry.IsIntegral X]
    (hg : 2 ≤ F.genus) (x : {x : X // IsClosed {x}}) :
    ∃ a : F.Sections, F.agree a ∧
      (∃ y, X.presheaf.germ (F.U y) y.val (F.mem y) (a y) ≠ 0) ∧
      ¬ IsUnit (X.presheaf.germ (F.U x) x.val (F.mem x) (a x)) := by
  let _ : ∀ x : {x : X // IsClosed {x}}, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  let p := ((F.affine x).primeIdealOf ⟨x.val, F.mem x⟩).asIdeal
  have : p.IsMaximal := (F.affine x).primeIdealOf_isMaximal_of_isClosed _ x.property
  have := finiteType_sections π (F.affine x)
  let _ := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing ℂ (Γ(X, F.U x) ⧸ p)
  have hd : Module.finrank ℂ (Γ(X, F.U x) ⧸ p) = 1 :=
    Module.finrank_of_bijective_algebraMap
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  let ev : F.forms →ₗ[ℂ] Γ(X, F.U x) ⧸ p :=
    (Ideal.Quotient.mkₐ ℂ p).toLinearMap.comp ((LinearMap.proj x).comp F.forms.subtype)
  have h : ¬ Injective ev := by
    intro inj
    have he := LinearMap.finrank_le_finrank_of_injective inj
    rw [hd] at he
    exact (by decide : ¬ (2 ≤ 1 : Prop)) (hg.trans he)
  obtain ⟨a, b, he, ne⟩ := Function.not_injective_iff.mp h
  let c := a - b
  have hn : ∃ y, X.presheaf.germ (F.U y) y.val (F.mem y) (c.val y) ≠ 0 := by
    by_contra! e
    apply ne
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext y
    apply germ_injective_of_isIntegral X y.val (F.mem y)
    exact (e y).trans (map_zero (X.presheaf.germ (F.U y) y.val (F.mem y)).hom).symm
  have hv : ev c = 0 := by rw [show c = a - b from rfl, map_sub, he, sub_self]
  have hp : c.val x ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hv
  refine ⟨c.val, c.property, hn, fun hu => ?_⟩
  apply ((F.affine x).mem_basicOpen_iff_notMem_primeIdealOf ⟨x.val, F.mem x⟩ _).mp _ hp
  exact (X.mem_basicOpen' _ _).mpr hu


end Liu1912.Cartan.Based
