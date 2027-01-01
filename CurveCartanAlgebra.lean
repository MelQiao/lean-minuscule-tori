module

public import CurveDiagramGroup
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Invariant.Basic

/-! Affine Cartan coordinates Sym(M) for the weight space M, with
the Weyl and diagram actions. A point over a complex algebra is
equivalently a linear functional on M. The action on functions is
covariant on roots, contravariant on Cartan points. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open SymmetricAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

abbrev Functions (M : Type) [AddCommGroup M] [Module ℂ M] := SymmetricAlgebra ℂ M

def linearRoot (a : R) : Functions M := ι ℂ M (P.root a)

variable {P}

def transport (g : P.Aut) : Functions M →ₐ[ℂ] Functions M :=
  lift ((ι ℂ M).comp g.weightEquiv.toLinearMap)

theorem transport_linear (g : P.Aut) (x : M) :
    transport g (ι ℂ M x) = ι ℂ M (g.weightEquiv x) :=
  lift_ι_apply _ _

theorem transport_one : transport (1 : P.Aut) = AlgHom.id ℂ (Functions M) := by
  apply SymmetricAlgebra.algHom_ext
  ext x
  exact transport_linear _ _

theorem transport_mul (g h : P.Aut) : transport (g * h) = (transport g).comp (transport h) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro x
  change transport (g * h) (ι ℂ M x) = transport g (transport h (ι ℂ M x))
  rw [transport_linear, transport_linear, transport_linear]
  rfl

variable {G : Type} [Group G] (χ : G →* P.Aut)

@[instance_reducible] def action : MulSemiringAction G (Functions M) where
  smul g x := transport (χ g) x
  smul_one g := map_one _
  smul_mul g := map_mul _
  smul_zero g := map_zero _
  smul_add g := map_add _
  one_smul x := by change transport (χ 1) x = x; rw [map_one, transport_one]; rfl
  mul_smul g h x := by
    change transport (χ (g * h)) x = transport (χ g) (transport (χ h) x)
    rw [map_mul, transport_mul]
    rfl

theorem action_comm :
    letI := action χ
    SMulCommClass G ℂ (Functions M) :=
  letI := action χ
  ⟨fun g z a => map_smul (transport (χ g)) z a⟩

theorem transport_root (g : G) (a : R) :
    linearRoot P ((χ g).indexEquiv a) = transport (χ g) (linearRoot P a) := by
  rw [linearRoot, linearRoot, transport_linear, RootPairing.Equiv.root_indexEquiv_eq_smul]
  rfl

theorem linear_points {B : Type} [CommRing B] [Algebra ℂ B] (t : M →ₗ[ℂ] B) (a : R) :
    lift t (linearRoot P a) = t (P.root a) := lift_ι_apply _ _

end Liu1912.Cartan.Based
