module

public import CurveHitSection

/-! Polynomial functions on a Lie space A. Only the linear image of
the adjoint action is needed. Invariance is equality in Sym(A*).
This avoids testing functions merely at points of a reduced ring. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open Module SymmetricAlgebra

variable {A : Type} [AddCommGroup A] [Module ℂ A]

abbrev Poly (A : Type) [AddCommGroup A] [Module ℂ A] := Functions (Dual ℂ A)

def pre (g : A →ₗ[ℂ] A) : Poly A →ₐ[ℂ] Poly A :=
  lift ((ι ℂ _).comp g.dualMap)

theorem pre_linear (g : A →ₗ[ℂ] A) (l : Dual ℂ A) :
    pre g (ι ℂ _ l) = ι ℂ _ (l.comp g) :=
  lift_ι_apply _ _

theorem pre_comp (g f : A →ₗ[ℂ] A) :
    (pre f).comp (pre g) = pre (g.comp f) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change pre f (pre g (ι ℂ _ l)) = pre _ (ι ℂ _ l)
  rw [pre_linear, pre_linear, pre_linear]
  rfl

def invariants (G : Subgroup (A ≃ₗ[ℂ] A)) : Subalgebra ℂ (Poly A) where
  carrier := {p | ∀ g ∈ G, pre g.toLinearMap p = p}
  mul_mem' := by
    intro x y hx hy g hg
    rw [map_mul, hx g hg, hy g hg]
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  algebraMap_mem' := by
    intro z g _
    exact AlgHom.commutes _ _
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun _ _ => map_one _

variable {G : Subgroup (A ≃ₗ[ℂ] A)}

theorem stable (f : A →ₗ[ℂ] A)
    (h : ∀ g ∈ G, ∃ k ∈ G, f.comp g.toLinearMap = k.toLinearMap.comp f)
    (p : invariants G) : pre f p.val ∈ invariants G := by
  intro g hg
  obtain ⟨k, hk, e⟩ := h g hg
  rw [← AlgHom.comp_apply, pre_comp, e, ← pre_comp, AlgHom.comp_apply, p.property k hk]

theorem scale_stable (z : ℂ) (p : invariants G) :
    pre (z • LinearMap.id) p.val ∈ invariants G := by
  apply stable
  intro g hg
  refine ⟨g, hg, ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

end Liu1912.Cartan.Based.Kostant
