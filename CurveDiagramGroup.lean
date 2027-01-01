module

public import CurveWeylImage
public import Mathlib.GroupTheory.SemidirectProduct

/-! The group W ⋊ Δ of the regular cover, constructed from a root
pairing and diagram automorphisms. The action on roots and the entire
kernel of the projection to Δ are computed, not given as parameters. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

theorem conjugate_root (u : P.Aut) (a : R) :
    u * RootPairing.Equiv.reflection P a * u⁻¹ =
      RootPairing.Equiv.reflection P (u.indexEquiv a) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply RootPairing.Equiv.weightHom_injective P
  simp only [map_mul, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  exact LinearEquiv.ext fun x => u.weightEquiv_reflection a x

theorem weyl_normal : P.weylGroup.Normal := by
  constructor
  intro x hx u
  induction hx using RootPairing.weylGroup.induction with
  | mem a => rw [conjugate_root]; exact P.reflection_mem_weylGroup _
  | one => simp
  | mul x y _ _ h₁ h₂ =>
    simpa only [mul_assoc, inv_mul_cancel_left] using P.weylGroup.mul_mem h₁ h₂

variable {Δ : Type} [Group Δ] {P} (η : Δ →* P.Aut)

def diagramAction : Δ →* MulAut P.weylGroup :=
  letI := weyl_normal P
  MulAut.conjNormal.comp η

abbrev GroupOf := SemidirectProduct P.weylGroup Δ (diagramAction η)

def symmetries : GroupOf η →* P.Aut :=
  SemidirectProduct.lift P.weylGroup.subtype η (fun _ => rfl)

@[instance_reducible] def indices : MulAction (GroupOf η) R := MulAction.compHom R (symmetries η)

def embed : P.weylGroup →* GroupOf η := SemidirectProduct.inl

def diagram : GroupOf η →* Δ := SemidirectProduct.rightHom

theorem onto : Surjective (diagram η) := SemidirectProduct.rightHom_surjective

theorem restrict_action (g : P.weylGroup) : symmetries η (embed η g) = g.val :=
  SemidirectProduct.lift_inl _ _ _ _

theorem mirror_index (a b : R) :
    letI := indices η
    mirror (embed η) a • b = P.reflectionPerm a b := by
  change (symmetries η (embed η (RootPairing.weylGroup.ofIdx P a))).indexEquiv b = _
  rw [restrict_action]
  rfl

variable [Fintype R] [P.IsCrystallographic] [P.IsReduced] (B : P.Base)
    {r : ℕ} (ι : Fin r ≃ B.support)

include B ι in
theorem finite_group [Finite Δ] : Finite (GroupOf η) := by
  have := Finite.of_injective _ (perm_faithful B ι)
  exact Finite.of_equiv _ (SemidirectProduct.equivProd).symm

theorem kernel :
    (diagram η).ker = Subgroup.closure (Set.range (walls (embed η) B ι)) := by
  rw [← full_image]
  exact SemidirectProduct.range_inl_eq_ker_rightHom.symm

end Liu1912.Cartan.Based
