module

public import CurveMinSpan
public import Unramified
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Liu v3, pp. 369 and 383–384. For the adjoint dual group the
character lattice is the root lattice. Use the integral cocharacters
rather than treating the scaled weight vectors as a basis. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Branch Quadratic FreeAbelianGroup
set_option maxHeartbeats 800000

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))

include spanP in
theorem integral_surjective : Function.Surjective (integralValue c h) := by
  intro f
  obtain ⟨m, rfl⟩ := spanP f
  obtain ⟨w, rfl⟩ := rename_surjective c h m
  exact ⟨w, (rename_value c h w).symm⟩

def rootCharacter : P.rootSpan ℤ →+ characters T :=
  AddMonoidHom.mk' (fun x =>
    ⟨AddMonoidHom.mk' (fun m => integralValue c h m x)
      (by intro a b; rw [map_add, LinearMap.add_apply]),
      fun m hm => by
        change integralValue c h m x = 0
        rw [(value_zero_iff c h m).mpr hm, LinearMap.zero_apply]⟩)
    (by
      intro x y
      apply Subtype.ext
      exact AddMonoidHom.ext fun m => map_add (integralValue c h m) x y)

theorem rootCharacter_eval (x : P.rootSpan ℤ) (j : Fin n) :
    evaluate j (rootCharacter c h x) = (integralLabels c h j).val x := by
  change integralValue c h (of j) x = _
  rw [integralValue, lift_apply_of]

include spanP in
theorem rootCharacter_bijective : Function.Bijective (rootCharacter c h) := by
  have := Module.Free.of_basis B.toWeightBasisInt
  have := Module.Finite.of_basis B.toWeightBasisInt
  let e := Module.evalEquiv ℤ (P.rootSpan ℤ)
  have onto := integral_surjective c h spanP
  constructor
  · intro x y he
    apply e.injective
    apply LinearMap.ext
    intro f
    obtain ⟨m, rfl⟩ := onto f
    exact congrArg (fun χ : characters T => χ.val m) he
  · intro χ
    have hk : (integralValue c h).ker ≤ χ.val.ker :=
      fun m hm => χ.property m ((value_zero_iff c h m).mp hm)
    let f := (integralValue c h).liftOfSurjective onto ⟨χ.val, hk⟩
    refine ⟨e.symm f.toIntLinearMap, Subtype.ext (AddMonoidHom.ext fun m => ?_)⟩
    change e (e.symm f.toIntLinearMap) (integralValue c h m) = χ.val m
    rw [e.apply_symm_apply]
    exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.surjInv_eq onto)
      ⟨χ.val, hk⟩ m

def rootCharacters : P.rootSpan ℤ ≃+ characters T :=
  AddEquiv.ofBijective _ (rootCharacter_bijective c h spanP)

theorem character_pairing (x : P.rootSpan ℤ) (j : Fin n) :
    evaluate j (rootCharacters c h spanP x) = (integralLabels c h j).val x :=
  rootCharacter_eval c h x j

/-- Read the orders of the actual root characters. -/
def orderVector : Unramified.Torus U T →+ Lattice P :=
  AddMonoidHom.mk' (fun a => ((ord.comp a).comp (rootCharacter c h)).toIntLinearMap)
    (by
      intro a b
      apply LinearMap.ext
      intro x
      exact map_add ord (a (rootCharacter c h x)) (b (rootCharacter c h x)))

theorem orderVector_rep (m : Words (Fin n)) :
    orderVector c h (Unramified.representative disc T m) = integralValue c h m :=
  LinearMap.ext fun x => Unramified.valuation disc m (rootCharacter c h x)

include spanP in
theorem orderVector_onto : Function.Surjective (orderVector c h) := by
  intro f
  obtain ⟨m, rfl⟩ := integral_surjective c h spanP f
  exact ⟨_, orderVector_rep c h m⟩

include spanP in
theorem orderVector_kernel :
    (Unramified.orders disc T).ker = (orderVector c h).ker := by
  apply SetLike.ext
  intro a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  constructor
  · intro ha
    exact LinearMap.ext fun x => congrFun ha (rootCharacter c h x)
  · intro ha
    funext χ
    obtain ⟨x, rfl⟩ := (rootCharacter_bijective c h spanP).surjective χ
    exact DFunLike.congr_fun ha x

/-- The unramified quotient is the full dual of the integral root
lattice. The map is defined by valuations, independently of ψ. -/
def ordinaryQuotient : Unramified.Q disc T ≃+ Lattice P :=
  (QuotientAddGroup.quotientAddEquivOfEq (orderVector_kernel c h spanP)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (orderVector_onto c h spanP))

theorem ordinaryQuotient_order (a : Unramified.Torus U T) (x : P.rootSpan ℤ) :
    ordinaryQuotient c h spanP (QuotientAddGroup.mk' (Unramified.orders disc T).ker a) x =
      ord (a (rootCharacters c h spanP x)) := rfl

theorem ordinaryQuotient_psi (m : Words (Fin n)) :
    ordinaryQuotient c h spanP (Unramified.psi disc T m) = integralValue c h m :=
  orderVector_rep c h m

theorem ordinaryQuotient_letter (j : Fin n) :
    ordinaryQuotient c h spanP (Unramified.psi disc T (of j)) = (integralLabels c h j).val := by
  rw [ordinaryQuotient_psi, integralValue, lift_apply_of]

end Liu1912.Cartan.Based.Xmin
