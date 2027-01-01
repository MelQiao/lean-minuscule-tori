module

public import CurveSliceAction
public import CurveInterpolation

/-! Upgrade the grading action of nonzero scalars to variable
coefficients, without reducedness or a domain hypothesis on B. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra
open Polynomial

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

def constant (x : Tuple S B) : Tuple S B[X] :=
  fun i => (IsScalarTower.toAlgHom ℂ B B[X]).toLinearMap.comp (x i)

omit [Fintype J] in
theorem specialize (x : Tuple S B) (u : B) :
    (fun i => (evaluate u).toLinearMap.comp (scaled grade X (constant x) i)) =
      scaled grade u x := by
  funext i
  apply LinearMap.ext
  intro l
  change eval u (X ^ (grade i + 1) * Polynomial.C (x i l)) = u ^ (grade i + 1) * x i l
  rw [eval_mul, eval_pow, eval_X, eval_C]

theorem Slice.image_eval (x : Tuple S B) (u : B) (b : weylRing P) :
    eval u (K.image (scaled grade X (constant x)) b) = K.image (scaled grade u x) b := by
  change evaluate u (K.image _ b) = _
  rw [K.image_map, specialize]

theorem Slice.image_scaled (x : Tuple S B) (u : B)
    {n : ℕ} (b : weylRing P) (hb : Degree n b.val) :
    K.image (scaled grade u x) b = u ^ n * K.image x b := by
  have e : K.image (scaled grade X (constant x)) b = X ^ n * Polynomial.C (K.image x b) := by
    apply interpolate
    intro z
    rw [K.image_eval, K.image_scalar z x b hb, eval_mul, eval_pow, eval_X, eval_C]
  rw [← K.image_eval, e, eval_mul, eval_pow, eval_X, eval_C]

theorem Slice.weighted (x : Tuple S B) (y : Tuple S D) (r : D →ₐ[ℂ] B) (u : B)
    (e : ∀ i l, r (y i l) = u ^ (grade i + 1) * x i l)
    {n : ℕ} (b : weylRing P) (hb : Degree n b.val) :
    r (K.image y b) = u ^ n * K.image x b := by
  have eq : (fun i => r.toLinearMap.comp (y i)) = scaled grade u x := by
    funext i
    exact LinearMap.ext (e i)
  rw [K.image_map, eq, K.image_scaled x u b hb]

theorem Slice.equivariant (x : Tuple S B) (r : B →ₐ[ℂ] B) (a : Δ)
    (e : ∀ i l, r (x i l) = x i (l.comp (δ i a).toLinearMap))
    (b : weylRing P) :
    r (K.image x b) = K.image x (onW (η a⁻¹) b) := by
  have eq : (fun i => r.toLinearMap.comp (x i)) = moved δ a x := by
    funext i
    exact LinearMap.ext (e i)
  rw [K.image_map, eq, K.image_moved]

end Liu1912.Cartan.Based.Kostant
