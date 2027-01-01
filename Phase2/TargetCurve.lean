module

public import TargetTwist
public import CurveGaloisLabels

/-! Construction 19.3(3) is used on the generic point of the actual
cover. Equal morphisms to the quotient give equal cocharacters.
No local coordinates or action formulas occur in this hypothesis. -/

@[expose] public section
noncomputable section
namespace Liu1912.Target
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal Curve Quadratic Branch
open scoped TensorProduct
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [Algebra X.functionField Y.functionField]
  {A M : Type} [CommRing A] [Bialgebra X.functionField A] [AddCommGroup M]
  (e : AddMonoidAlgebra Y.functionField M ≃ₐc[Y.functionField] Y.functionField ⊗[X.functionField] A)
  (weights : Fin n → M →+ ℤ)

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)

/-- The last assertion of Construction 19.3(3), tested on affine
coordinate functions a of the generic centralizer. -/
def ByLabel : Prop :=
  ∀ u : H₀ →+* H₀, u.comp (genericPull f) = genericPull f →
    ∀ i j, generic_label ρ f hf u i = generic_label ρ f hf (RingHom.id H₀) j →
      ∀ a, AddMonoidAlgebra.mapRingHom ℤ u (atLabel e (weights i) a) =
        atLabel e (weights j) a

variable (law : ByLabel ρ f hf e weights) (q : M ≃+ characters T)
  (pair : ∀ i x, weights i x = evaluate i (q x))

include law in
omit [NeZero n] in
theorem atLabel_move (g : G) (j : Fin n) (a : A) :
    AddMonoidAlgebra.mapRingHom ℤ (genericPull (ρ g).asIso.hom)
      (atLabel e (weights (g • j)) a) = atLabel e (weights j) a := by
  apply law _ (generic_triangle _ _ _ (hf g))
  exact generic_label_move ρ f hf (RingHom.id H₀) g j

include law in
omit [NeZero n] in
theorem by_label_move (v : H₀ →+* L) (g : G) (j : Fin n) (a : A) :
    AddMonoidAlgebra.mapRingHom ℤ (v.comp (genericPull (ρ g).asIso.hom))
      (atLabel e (weights (g • j)) a) =
    AddMonoidAlgebra.mapRingHom ℤ v (atLabel e (weights j) a) := by
  rw [AddMonoidAlgebra.mapRingHom_comp, RingHom.comp_apply,
    atLabel_move ρ f hf e weights law]

omit [NeZero n] in
include law in
/-- One actual generic cocharacter fixes the orientation of all the
others, even though inversion preserves equivariance and zero order. -/
theorem one_axis (e' : AddMonoidAlgebra H₀ M ≃ₐc[H₀] H₀ ⊗[F₀] A)
    (law' : ByLabel ρ f hf e' weights) (i : Fin n)
    (hi : ∀ a, atLabel e' (weights i) a = atLabel e (weights i) a) (j : Fin n) (a : A) :
    atLabel e' (weights j) a = atLabel e (weights j) a := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G j i
  rw [← atLabel_move ρ f hf e weights law g j, ← atLabel_move ρ f hf e' weights law' g j,
    hg, hi]

variable [Algebra X.functionField K] [Algebra X.functionField L] [IsScalarTower X.functionField K L]

include law pair in
theorem curve_action (v : H₀ →ₐ[F₀] L) (s : G) (b : Branch T) (hb : ∀ i, s • i = b.s i)
    (conjugate : ∀ z, v (genericPull (ρ s).asIso.hom z) = twist (v z))
    (χ : characters T) :
    tau (K ⊗[F₀] A) (branchSplit e v q (mon _ χ)) = branchSplit e v q (mon _ (b.act χ)) := by
  let w : H₀ →ₐ[F₀] L :=
    ⟨v.toRingHom.comp (genericPull (ρ s).asIso.hom), fun z => by
      change v (genericPull (ρ s).asIso.hom (algebraMap F₀ H₀ z)) = _
      rw [conjugate, v.commutes, IsScalarTower.algebraMap_apply F₀ K L]
      exact fixed_base _⟩
  apply branch_action e v w conjugate b q weights pair _ χ
  intro i a
  rw [← hb]
  exact by_label_move ρ f hf e weights law v.toRingHom s i a

end Liu1912.Target
