module

public import CurvePrincipalSpace

/-! Lie and group actions entering the pinned construction. Q
denotes the complex points of the adjoint group, Ad its action on
L. Compatibility with the diagram action and the simple-root
specification of the cocharacter are the input action laws. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} (pin : Xmin.Pinned η B)
    [P.IsCrystallographic] {Q : Type} [Group Q]

structure Actions (ι : Fin r ≃ B.support) (b : LieAlgebra.Basis (Fin r) H)
    (pin : Xmin.Pinned η B) (Ad : Q →* (L ≃ₗ[ℂ] L)) where
  matrix : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j
  bracket : ∀ q x y, Ad q ⁅x, y⁆ = ⁅Ad q x, Ad q y⁆
  cochar : ℂˣ →* Q
  pos : ∀ z i, Ad (cochar z) (b.e i) = z.val • b.e i
  neg : ∀ z i, Ad (cochar z) (b.f i) = (z⁻¹ : ℂˣ).val • b.f i
  outer : Δ →* MulAut Q
  act : Δ →* (L ≃ₗ[ℂ] L)
  commute : ∀ a q x, act a (Ad q x) = Ad (outer a q) (act a x)
  lie : ∀ a x y, act a ⁅x, y⁆ = ⁅act a x, act a y⁆
  upper : ∀ a i, act a (b.e i) = b.e (pin.nodes ι a i)
  lower : ∀ a i, act a (b.f i) = b.f (pin.nodes ι a i)

variable {ι b pin} {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)

theorem Actions.stable (j : Exponent B ι b) (a : Δ) (v : pieces B ι b j) :
    D.act a v.val ∈ pieces B ι b j := by
  have m := cartan_move B ι b pin a (D.act a) (D.lie a) (D.upper a) (D.lower a) (grading B)
  rw [grade_fixed B ι pin a] at m
  have e := raising_fixed B ι b pin a (D.act a) (D.lie a) (D.upper a) (D.lower a)
  obtain ⟨hv, he⟩ := (part_iff B ι b _ _).mp v.property
  apply (part_iff B ι b _ _).mpr
  constructor
  · rw [← m, ← D.lie, hv, map_smul]
  · rw [← e, ← D.lie, he, map_zero]

def Actions.onPiece (j : Exponent B ι b) :
    Δ →* (pieces B ι b j ≃ₗ[ℂ] pieces B ι b j) where
  toFun a :=
    { toFun v := ⟨_, D.stable j a v⟩
      invFun v := ⟨_, D.stable j a⁻¹ v⟩
      left_inv v := Subtype.ext (by
        change D.act a⁻¹ (D.act a v.val) = v.val
        rw [map_inv]
        exact (D.act a).symm_apply_apply _)
      right_inv v := Subtype.ext (by
        change D.act a (D.act a⁻¹ v.val) = v.val
        rw [map_inv]
        exact (D.act a).apply_symm_apply _)
      map_add' v w := Subtype.ext (map_add (D.act a) v.val w.val)
      map_smul' c v := Subtype.ext (map_smul (D.act a) c v.val) }
  map_one' := by
    ext v
    change D.act 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' a c := by
    ext v
    change D.act (a * c) v.val = D.act a (D.act c v.val)
    rw [map_mul, mul_apply_eq_comp]

theorem Actions.scaling (j : Exponent B ι b) (v : pieces B ι b j) (z : ℂˣ) :
    Ad (D.cochar z) v.val = z.val ^ degree B ι b j • v.val :=
  grade_scaling B ι b D.matrix z _ (D.bracket _) (D.pos z) (D.neg z)
    ((part_iff B ι b _ _).mp v.property).1

end Liu1912.Cartan.Based.Principal
