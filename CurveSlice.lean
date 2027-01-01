module

public import CurveChevalley

/-! Coordinates of f₋ + h in the Lie space. Here S i is the
summand of grade (grade i), δ is its diagram action and ρ takes
values in the adjoint action. We do not need a choice of basic
invariants, or the inverse of the Kostant isomorphism. -/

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

structure Slice (η : Δ →* P.Aut) (G : Subgroup (A ≃ₗ[ℂ] A)) (t : N →ₗ[ℂ] A)
    (grade : J → ℕ) (δ : ∀ i, Δ →* (S i ≃ₗ[ℂ] S i)) where
  C : Chevalley P G t
  f : A
  inc : ∀ i, S i →ₗ[ℂ] A
  ρ : ℂˣ →* G
  low : ∀ z, (ρ z).val f = (z⁻¹ : ℂˣ).val • f
  high : ∀ z i v, (ρ z).val (inc i v) = z.val ^ grade i • inc i v
  act : Δ →* (A ≃ₗ[ℂ] A)
  normalizes : ∀ a g, g ∈ G → ∃ k ∈ G,
    (act a).toLinearMap.comp g.toLinearMap = k.toLinearMap.comp (act a).toLinearMap
  cartan : ∀ a v, act a (t v) = t ((η a⁻¹).coweightEquiv v)
  fixed : ∀ a, act a f = f
  stable : ∀ a i v, act a (inc i v) = inc i (δ i a v)

abbrev Tuple {J : Type} (S : J → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    (B : Type) [CommRing B] [Algebra ℂ B] := ∀ i, Dual ℂ (S i) →ₗ[ℂ] B

variable (K : Slice η G t grade δ)
    {B D : Type} [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]

def Slice.atLie (x : Tuple S B) : Dual ℂ A →ₗ[ℂ] B :=
  (Algebra.linearMap ℂ B).comp (Dual.eval ℂ A K.f) + ∑ i, (x i).comp (K.inc i).dualMap

theorem Slice.atLie_apply (x : Tuple S B) (l : Dual ℂ A) :
    K.atLie x l = algebraMap ℂ B (l K.f) + ∑ i, x i (l.comp (K.inc i)) := by
  rw [atLie, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

def Slice.liePoint (x : Tuple S B) : Poly A →ₐ[ℂ] B := lift (K.atLie x)

theorem Slice.lie_linear (x : Tuple S B) (l : Dual ℂ A) :
    K.liePoint x (ι ℂ _ l) = algebraMap ℂ B (l K.f) + ∑ i, x i (l.comp (K.inc i)) :=
  (lift_ι_apply _ _).trans (K.atLie_apply x l)

def Slice.image (x : Tuple S B) : weylRing P →ₐ[ℂ] B :=
  (K.liePoint x).comp K.C.extend

theorem Slice.natural (x : Tuple S B) (r : B →ₐ[ℂ] D) :
    r.comp (K.liePoint x) = K.liePoint (fun i => r.toLinearMap.comp (x i)) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change r (K.liePoint x (ι ℂ _ l)) = K.liePoint _ (ι ℂ _ l)
  rw [lie_linear, lie_linear, map_add, map_sum, AlgHom.commutes]
  rfl

theorem Slice.image_map (x : Tuple S B) (r : B →ₐ[ℂ] D) (b : weylRing P) :
    r (K.image x b) = K.image (fun i => r.toLinearMap.comp (x i)) b := by
  change r (K.liePoint x (K.C.extend b)) = _
  rw [← AlgHom.comp_apply, K.natural]
  rfl

end Liu1912.Cartan.Based.Kostant
