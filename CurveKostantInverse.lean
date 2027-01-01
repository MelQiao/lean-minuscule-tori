module

public import CurveKostant

/-! Recover equivariance and the individual weights from the
ungraded algebra equivalence. The comparison with transition
functions uses all homogeneous invariants. -/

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
    {E : Type} [CommRing E] [Algebra ℂ E] (hk : K.IsKostant)

def Slice.decode (hk : K.IsKostant) (f : weylRing P →ₐ[ℂ] B) : Tuple S B :=
  (K.points hk).symm f

theorem Slice.image_decode (hk : K.IsKostant) (f : weylRing P →ₐ[ℂ] B) :
    K.image (K.decode hk f) = f := by
  rw [← K.points_apply hk]
  exact Equiv.apply_symm_apply _ _

theorem Slice.decode_image (hk : K.IsKostant) (x : Tuple S B) :
    K.decode hk (K.image x) = x := by
  rw [← K.points_apply hk]
  exact Equiv.symm_apply_apply _ _

theorem Slice.decode_equivariant (f : weylRing P →ₐ[ℂ] B) (r : B →ₐ[ℂ] B) (a : Δ)
    (e : ∀ b : weylRing P, r (f b) = f (onW (η a⁻¹) b)) (i : J) (l : Dual ℂ (S i)) :
    r (K.decode hk f i l) = K.decode hk f i (l.comp (δ i a).toLinearMap) := by
  have eq : (fun j => r.toLinearMap.comp (K.decode hk f j)) = moved δ a (K.decode hk f) := by
    apply (K.image_bijective hk B).injective
    apply AlgHom.ext
    intro b
    rw [← K.image_map, K.image_moved, K.image_decode]
    exact e b
  exact congrArg (fun w : Tuple S B => w i l) eq

theorem Slice.decode_weighted [Finite P.weylGroup] (f : weylRing P →ₐ[ℂ] B)
    (g : weylRing P →ₐ[ℂ] D) (r : B →ₐ[ℂ] E) (s : D →ₐ[ℂ] E) (u : E)
    (e : ∀ n (b : weylRing P), Degree n b.val → s (g b) = u ^ n * r (f b))
    (i : J) (l : Dual ℂ (S i)) :
    s (K.decode hk g i l) = u ^ (grade i + 1) * r (K.decode hk f i l) := by
  have eq : (fun j => s.toLinearMap.comp (K.decode hk g j)) =
      scaled grade u (fun j => r.toLinearMap.comp (K.decode hk f j)) := by
    apply (K.image_bijective hk E).injective
    apply AlgHom.toRingHom_injective
    apply invariant_ext
    intro n b hb
    simp only [AlgHom.coe_toRingHom]
    rw [← K.image_map, K.image_scaled _ _ _ hb, ← K.image_map, K.image_decode, K.image_decode]
    exact e n b hb
  exact congrArg (fun w : Tuple S E => w i l) eq

end Liu1912.Cartan.Based.Kostant
