module

public import CurveSliceWeight

/-! Optional reverse direction. The extra hypothesis is exactly
bijectivity of restriction of invariant polynomials along
s ↦ f₋ + s, the second isomorphism in (19.1), before twisting.
It gives a bijection of points over every complex algebra. -/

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

abbrev SliceRing {J : Type} (S : J → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] :=
  Functions (∀ i, Dual ℂ (S i))

open scoped Classical in
def genericTuple {J : Type} (S : J → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] :
    Tuple S (SliceRing S) :=
  fun i => (ι ℂ _).comp (LinearMap.single ℂ (fun j => Dual ℂ (S j)) i)

open scoped Classical in
def asPoint : Tuple S B ≃ (SliceRing S →ₐ[ℂ] B) :=
  (LinearMap.lsum ℂ (fun i => Dual ℂ (S i)) ℂ).toEquiv.trans lift

theorem asPoint_genericTuple (x : Tuple S B) (i : J) (l : Dual ℂ (S i)) :
    asPoint x (genericTuple S i l) = x i l := by
  classical
  change lift (LinearMap.lsum ℂ (fun j => Dual ℂ (S j)) ℂ x)
    (ι ℂ _ (Pi.single i l)) = _
  rw [lift_ι_apply, LinearMap.lsum_piSingle]

def Slice.pullback : invariants G →ₐ[ℂ] SliceRing S :=
  (K.liePoint (genericTuple S)).comp (invariants G).val

def Slice.IsKostant : Prop := Function.Bijective K.pullback

def Slice.ringEquiv (hk : K.IsKostant) : weylRing P ≃ₐ[ℂ] SliceRing S :=
  K.C.iso.symm.trans (AlgEquiv.ofBijective K.pullback hk)

def Slice.points (hk : K.IsKostant) : Tuple S B ≃ (weylRing P →ₐ[ℂ] B) :=
  asPoint.trans ((K.ringEquiv hk).symm.arrowCongr (AlgEquiv.refl : B ≃ₐ[ℂ] B))

theorem Slice.points_apply (hk : K.IsKostant) (x : Tuple S B) :
    K.points hk x = K.image x := by
  apply AlgHom.ext
  intro b
  change asPoint x (K.image (genericTuple S) b) = _
  rw [K.image_map]
  have e : (fun i => (asPoint x).toLinearMap.comp (genericTuple S i)) = x :=
    funext fun i => LinearMap.ext (asPoint_genericTuple x i)
  rw [e]

theorem Slice.image_bijective (hk : K.IsKostant) (B : Type) [CommRing B] [Algebra ℂ B] :
    Function.Bijective (K.image (B := B)) := by
  rw [← show ⇑(K.points hk) = K.image (B := B) from funext (K.points_apply hk)]
  exact Equiv.bijective _

end Liu1912.Cartan.Based.Kostant
