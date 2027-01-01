module

public import CurveSlice

/-! Evaluate the actual Lie polynomial on f₋ + h. A left diagram
action pulls the coefficient back by precomposition. The operation
z Ad(ρ(z)) fixes f₋ and acts on grade j with weight j+1. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A}
    {J : Type} [Fintype J] {S : J → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {grade : J → ℕ} {δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)}
    (K : Slice η G t grade δ)
    {B D : Type} [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]

def moved (δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)) (a : Δ) (x : Tuple S B) : Tuple S B :=
  fun i => (x i).comp (δ i a).toLinearMap.dualMap

theorem Slice.moved_point (a : Δ) (x : Tuple S B) :
    K.liePoint (moved δ a x) = (K.liePoint x).comp (pre (K.act a).toLinearMap) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change K.liePoint _ (ι ℂ _ l) = K.liePoint x (pre _ (ι ℂ _ l))
  rw [pre_linear, lie_linear, lie_linear, LinearMap.comp_apply, LinearEquiv.coe_coe, K.fixed]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (x i)
  apply LinearMap.ext
  intro v
  exact congrArg l (K.stable a i v).symm

theorem Slice.image_moved (a : Δ) (x : Tuple S B) (b : weylRing P) :
    K.image (moved δ a x) b = K.image x (onW (η a⁻¹) b) := by
  change K.liePoint _ (K.C.extend b) = K.liePoint x _
  rw [K.moved_point, AlgHom.comp_apply, K.C.diagram _ _ (K.cartan a) (K.normalizes a)]
  rfl

def scaled (grade : J → ℕ) (u : B) (x : Tuple S B) : Tuple S B :=
  fun i => u ^ (grade i + 1) • x i

theorem Slice.scale_point (z : ℂˣ) (x : Tuple S B) :
    K.liePoint (scaled grade (algebraMap ℂ B z.val) x) =
      ((K.liePoint x).comp (pre (K.ρ z).val.toLinearMap)).comp (pre (z.val • LinearMap.id)) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change K.liePoint _ (ι ℂ _ l) = K.liePoint x (pre _ (pre _ (ι ℂ _ l)))
  rw [pre_linear, pre_linear, lie_linear, lie_linear]
  congr 1
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, K.low, smul_smul, Units.mul_inv, one_smul]
  · apply Finset.sum_congr rfl
    intro i _
    have e : ((l.comp (z.val • LinearMap.id)).comp (K.ρ z).val.toLinearMap).comp (K.inc i) =
        z.val ^ (grade i + 1) • l.comp (K.inc i) := by
      ext v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearEquiv.coe_coe, K.high, smul_smul, pow_succ, map_smul]
    rw [e, map_smul, Algebra.smul_def, map_pow]
    rfl

theorem Slice.image_scalar (z : ℂˣ) (x : Tuple S B)
    {n : ℕ} (b : weylRing P) (hb : Degree n b.val) :
    K.image (scaled grade (algebraMap ℂ B z.val) x) b =
      (algebraMap ℂ B z.val) ^ n * K.image x b := by
  change K.liePoint _ (K.C.extend b) = _
  rw [K.scale_point, AlgHom.comp_apply, AlgHom.comp_apply, K.C.homogeneous _ b hb,
    map_smul, K.C.invariant _ (K.ρ z).property b, map_smul, Algebra.smul_def, map_pow]
  rfl

end Liu1912.Cartan.Based.Kostant
