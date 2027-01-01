module

public import CurvePrincipalPoint
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The inclusions of the principal subspaces stay jointly injective
over arbitrary complex algebras, before taking the invariant quotient. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] {B : P.Base} {r : ℕ} {ι : Fin r ≃ B.support}
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    {b : LieAlgebra.Basis (Fin r) H}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {pin : Xmin.Pinned η B}
    [P.IsCrystallographic] {Q : Type} [Group Q]
    {Ad : Q →* (L ≃ₗ[ℂ] L)} (D : Actions ι b pin Ad)
    [Module.Finite ℂ L] (C : Kostant.Chevalley P Ad.range (cartan B ι b))


omit [P.IsCrystallographic] [Module.Finite ℂ L] in
theorem extend_functionals
    (q : ∀ j, Dual ℂ (pieces B ι b j)) :
    ∃ l : Dual ℂ L, ∀ j, l.comp (pieces B ι b j).subtype = q j := by
  classical
  obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective (sum_injective B ι b)
    (DFinsupp.lsum ℕ q)
  refine ⟨l, fun j => LinearMap.ext fun x => ?_⟩
  have h := DFunLike.congr_fun hl (DFinsupp.single j x)
  rw [LinearMap.dualMap_apply, DFinsupp.lsum_single,
    DFinsupp.lsum_single] at h
  exact h

omit [P.IsCrystallographic] in
theorem sum_duals_injective (U : Type) [CommRing U] [Algebra ℂ U] :
    Function.Injective (fun x : Kostant.Tuple (fun j => ↥(pieces B ι b j)) U =>
      fun l : Dual ℂ L => ∑ j, x j (l.comp (pieces B ι b j).subtype)) := by
  classical
  intro x y h
  funext i
  apply LinearMap.ext
  intro l
  obtain ⟨q,hq⟩ := extend_functionals (B := B) (ι := ι) (b := b) (Pi.single i l)
  have e := congrFun h q
  dsimp only at e
  have ev (z : Kostant.Tuple (fun j => ↥(pieces B ι b j)) U) :
      ∑ j, z j (q.comp (pieces B ι b j).subtype) = z i l := by
    rw [Finset.sum_eq_single i]
    · rw [hq, Pi.single_eq_same]
    · intro j _ hji
      rw [hq, Pi.single_eq_of_ne hji, map_zero]
    · simp
  rwa [ev x, ev y] at e

theorem Actions.liePoint_injective (U : Type) [CommRing U] [Algebra ℂ U] :
    Function.Injective ((D.slice C).liePoint (B := U)) := by
  intro x y h
  apply sum_duals_injective U
  funext q
  have e := DFunLike.congr_fun h (SymmetricAlgebra.ι ℂ _ q)
  rw [D.slice_formula C, D.slice_formula C, add_right_inj] at e
  exact e

omit [P.IsCrystallographic] in
theorem higgs_injective (U : Type) [CommRing U] [Algebra ℂ U] :
    Function.Injective (higgs (B := B) (ι := ι) (b := b) (U := U)) := by
  intro x y h
  have he : (fun j => Hit.test (pieces B ι b j) U (x j)) =
      (fun j => Hit.test (pieces B ι b j) U (y j)) := by
    apply sum_duals_injective U
    funext l
    have e := DFunLike.congr_fun (congrArg (Hit.test L U) h) l
    rw [test_higgs, test_higgs, add_right_inj] at e
    exact e
  exact funext fun j => (Hit.test _ U).injective (congrFun he j)

end Liu1912.Cartan.Based.Principal
