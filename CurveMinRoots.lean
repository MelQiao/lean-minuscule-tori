module

public import CurveMinTable
public import CurveDiagramGroup

/-! Nonzero minuscule coweights in a root system with a numbered base.
Simple-root evaluations determine a coweight by perfect duality. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

def Xmin := {y : N // y ≠ 0 ∧ ∀ a, P.root' a y ∈ ({-1, 0, 1} : Set ℂ)}

variable {P}

namespace Xmin

/-- The inverse to the contravariant coweight map gives the left action. -/
instance autAction : MulAction P.Aut (Xmin P) where
  smul g y := ⟨g.coweightEquiv.symm y.val, by
    constructor
    · exact (map_ne_zero_iff g.coweightEquiv.symm g.coweightEquiv.symm.injective).mpr y.property.1
    · intro a
      obtain ⟨b, rfl⟩ := g.indexEquiv.surjective a
      rw [g.root'_coweightEquiv]
      exact y.property.2 b⟩
  one_smul y := by
    apply Subtype.ext
    exact (1 : P.Aut).coweightEquiv.symm_apply_eq.mpr rfl
  mul_smul g h y := by
    apply Subtype.ext
    apply (g * h).coweightEquiv.symm_apply_eq.mpr
    change y.val = h.coweightEquiv (g.coweightEquiv
      (g.coweightEquiv.symm (h.coweightEquiv.symm y.val)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem reflect_eval (a b : R) (y : N) :
    P.root' (P.reflectionPerm a b) y = P.root' b (P.coreflection a y) :=
  transpose (RootPairing.weylGroup.ofIdx P a) y b

theorem reflect_val (a : R) (y : Xmin P) :
    (RootPairing.Equiv.reflection P a • y).val = P.coreflection a y.val := by
  apply (RootPairing.Equiv.reflection P a).coweightEquiv.symm_apply_eq.mpr
  rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_same]

variable (B : P.Base) {n r : ℕ} [NeZero n] {k : ℤ}
    (ι : Fin r ≃ B.support) (T : Table n r k)

variable [P.IsRootSystem]

include B ι in
theorem simple_ext {y z : N}
    (h : ∀ i, P.root' (ι i).val y = P.root' (ι i).val z) : y = z := by
  apply P.flip.toPerfPair.injective
  apply B.toWeightBasis.ext
  intro a
  obtain ⟨i, rfl⟩ := ι.surjective a
  rw [B.toWeightBasis_apply]
  exact h i

include B ι in
theorem finite : Finite (Xmin P) := by
  let S := ({-1, 0, 1} : Set ℂ)
  have hS : S.Finite := ((Set.finite_singleton 1).insert 0).insert (-1)
  let _ := hS.fintype
  let f : Xmin P → Fin r → S := fun y i =>
    ⟨P.root' (ι i).val y.val, y.property.2 _⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (simple_ext B ι (fun i => congrArg Subtype.val (congrFun h i)))

def weight (t : Fin n) : N :=
  P.flip.toPerfPair.symm (B.toWeightBasis.constr ℂ (fun a => (T.label t (ι.symm a) : ℂ)))

theorem simple_value (t : Fin n) (i : Fin r) :
    P.root' (ι i).val (weight B ι T t) = (T.label t i : ℂ) := by
  change P.flip.toPerfPair (weight B ι T t) (P.root (ι i).val) = _
  rw [weight, LinearEquiv.apply_symm_apply, ← B.toWeightBasis_apply,
    Module.Basis.constr_basis, Equiv.symm_apply_apply]

theorem weight_ne (t : Fin n) : weight B ι T t ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := T.nontrivial t
  have e := simple_value B ι T t i
  rw [h, map_zero] at e
  exact hi (by exact_mod_cast e.symm)

variable [P.IsCrystallographic]

def Numbered : Prop := ∀ j i, P.pairingIn ℤ (ι j).val (ι i).val = T.entry j i

variable {B ι T} (c : Numbered B ι T) (h : T.Checked)

omit [P.IsRootSystem] in
include c in
theorem step_eval {x : Fin r → ℤ} {y : N}
    (hy : ∀ j, P.root' (ι j).val y = (x j : ℂ)) (i j : Fin r) :
    P.root' (ι j).val (P.coreflection (ι i).val y) = (T.move x i j : ℂ) := by
  rw [RootPairing.coreflection_apply, map_sub, map_smul, hy, hy,
    RootPairing.root'_coroot_eq_pairing, ← RootPairing.algebraMap_pairingIn P ℤ, c]
  simp only [Table.move, Int.cast_sub, Int.cast_mul, smul_eq_mul, algebraMap_int_eq, Int.coe_castRingHom]

include c h in
theorem reflect_weight (i : Fin r) (t : Fin n) :
    P.coreflection (ι i).val (weight B ι T t) = weight B ι T (T.s i t) := by
  apply simple_ext B ι
  intro j
  rw [step_eval c (simple_value B ι T t), simple_value, h.simple]

variable [Fintype R] [P.IsReduced]

include c h in
theorem values (a : R) (t : Fin n) :
    P.root' a (weight B ι T t) ∈ ({-1, 0, 1} : Set ℂ) := by
  revert t
  apply RootPairing.Base.induction_reflect (b := B) a
  · intro a ha t
    rw [opposite (coordinates (P := P) (weight B ι T t)) a]
    have ht := ha t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with e | e | e <;> simp [e]
  · intro a ha t
    obtain ⟨i, hi⟩ := ι.surjective ⟨a, ha⟩
    rw [← show (ι i).val = a from congrArg Subtype.val hi, simple_value]
    have e := T.bounds t i
    have : T.label t i = -1 ∨ T.label t i = 0 ∨ T.label t i = 1 := by omega
    rcases this with e | e | e <;> simp [e]
  · intro a b ha hb t
    obtain ⟨i, hi⟩ := ι.surjective ⟨b, hb⟩
    rw [← show (ι i).val = b from congrArg Subtype.val hi, reflect_eval, reflect_weight c h]
    exact ha _

def letter (c : Numbered B ι T) (h : T.Checked) (t : Fin n) : Xmin P :=
  ⟨weight B ι T t, weight_ne B ι T t, fun a => values c h a t⟩

theorem letter_injective : Injective (letter c h) := by
  intro t u e
  apply h.separate
  intro i
  have he := congrArg (fun y : Xmin P => P.root' (ι i).val y.val) e
  change P.root' (ι i).val (weight B ι T t) = P.root' (ι i).val (weight B ι T u) at he
  rw [simple_value, simple_value] at he
  exact_mod_cast he

end Xmin
end Liu1912.Cartan.Based
