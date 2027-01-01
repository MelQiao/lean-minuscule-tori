module

public import CurveInvariantGrade

/-! Changing the basis of the canonical line scales the Cartan
coordinate by an invertible function. The scalar is allowed to vary
on the auxiliary curve and along arbitrary base changes. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.PairGlue
open AlgebraicGeometry CategoryTheory Limits CurveScheme

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

abbrev sym (M : Type) [AddCommGroup M] [Module ℂ M] := CommRingCat.of (Functions M)
abbrev invRing (P : RootPairing R ℂ M N) := CommRingCat.of (weylRing P)

def inclusion (P : RootPairing R ℂ M N) : invRing P ⟶ sym M :=
  CommRingCat.ofHom (algebraMap (weylRing P) (Functions M))

abbrev lin (v : M) := SymmetricAlgebra.ι ℂ M v

variable {A B : CommRingCat.{0}} (t : sym M ⟶ A)

def dilate (u : A) : sym M ⟶ A :=
  letI := (t.hom.comp (algebraMap ℂ (Functions M))).toAlgebra
  let z : Functions M →ₐ[ℂ] A := ⟨t.hom, fun _ => rfl⟩
  CommRingCat.ofHom (SymmetricAlgebra.lift (u • (z.toLinearMap.comp (SymmetricAlgebra.ι ℂ M)))).toRingHom

theorem dilate_lin (u : A) (v : M) : dilate t u (lin v) = u * t (lin v) := by
  let _ := (t.hom.comp (algebraMap ℂ (Functions M))).toAlgebra
  let z : Functions M →ₐ[ℂ] A := ⟨t.hom, fun _ => rfl⟩
  exact SymmetricAlgebra.lift_ι_apply (u • (z.toLinearMap.comp (SymmetricAlgebra.ι ℂ M))) _

theorem dilate_const (u : A) (z : ℂ) :
    dilate t u (algebraMap ℂ (Functions M) z) = t (algebraMap ℂ (Functions M) z) := by
  let _ := (t.hom.comp (algebraMap ℂ (Functions M))).toAlgebra
  let a : Functions M →ₐ[ℂ] A := ⟨t.hom, fun _ => rfl⟩
  exact (SymmetricAlgebra.lift (u • (a.toLinearMap.comp (SymmetricAlgebra.ι ℂ M)))).commutes z

theorem dilate_degree (u : A) {n : ℕ} {b : Functions M} (hb : Degree n b) :
    dilate t u b = u ^ n * t b :=
  homogeneous_rescale _ _ u (dilate_const t u) (dilate_lin t u) hb

theorem sym_ext (r : sym M ⟶ A)
    (hc : ∀ z, t (algebraMap ℂ (Functions M) z) = r (algebraMap ℂ (Functions M) z))
    (hl : ∀ v, t (lin v) = r (lin v)) : t = r := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  induction (show Functions M from b) using SymmetricAlgebra.induction with
  | algebraMap z => exact hc z
  | ι x => exact hl x
  | mul _ _ h k => rw [map_mul, map_mul, h, k]
  | add _ _ h k => rw [map_add, map_add, h, k]

theorem dilate_post (u : A) (f : A ⟶ B) :
    dilate t u ≫ f = dilate (t ≫ f) (f u) := by
  apply sym_ext
  · intro z
    rw [dilate_const, CommRingCat.comp_apply, dilate_const, CommRingCat.comp_apply]
  · intro v
    rw [dilate_lin, CommRingCat.comp_apply, dilate_lin, map_mul, CommRingCat.comp_apply]

theorem dilate_one : dilate t 1 = t := by
  apply sym_ext _ _ (dilate_const _ _)
  intro v
  rw [dilate_lin, one_mul]

theorem dilate_mul (u v : A) : dilate (dilate t v) u = dilate t (u * v) := by
  apply sym_ext
  · intro z
    rw [dilate_const, dilate_const, dilate_const]
  · intro w
    rw [dilate_lin, dilate_lin, dilate_lin, mul_assoc]

end Liu1912.Cartan.Based.PairGlue
