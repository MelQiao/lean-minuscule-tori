module

public import CurveLieIdentification
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.DFinsupp

/-! Definition 14.1(1) and Set-up 19.1(a)(iv). At every nonzero
integer degree the graded Lie algebra is the direct sum of the
one-dimensional root spaces of that height. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra LieAlgebra.IsKilling

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    (B : P.Base)

theorem principal_height (a : R) :
    principal B (P.rootSpanMem ℤ a) = B.height a := by
  obtain ⟨f, -, -, hf⟩ := B.exists_root_eq_sum_int a
  have h : P.rootSpanMem ℤ a = ∑ i ∈ B.support, f i • P.rootSpanMem ℤ i := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hf
  rw [h, RootPairing.Base.height_eq_sum hf, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, principal_simple B ⟨i, hi⟩, smul_eq_mul, mul_one]

variable [P.IsRootSystem]

theorem grading_height (a : R) : P.root' a (grading B) = (B.height a : ℂ) := by
  rw [grading, Xmin.realize_root, principal_height]

variable {r : ℕ} (ι : Fin r ≃ B.support)
    {L : Type} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis (Fin r) H)
    [Finite R] [P.IsCrystallographic] [P.IsReduced] [Module.Finite ℂ L] [IsKilling ℂ L]
    (m : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)

theorem eigenspace_eq_rootSpaces (j : ℤ) (hj : j ≠ 0) :
    letI := b.isCartanSubalgebra
    (ad ℂ L (cartan B ι b (grading B))).eigenspace (j : ℂ) =
      ⨆ a : {a : R // B.height a = j},
        (rootSpace H ((identify b B ι m).indexEquiv a.val).val).toSubmodule := by
  let := b.isCartanSubalgebra
  let E := (ad ℂ L (cartan B ι b (grading B))).eigenspace
  let T := ⨆ k ∈ ({(j : ℂ)}ᶜ : Set ℂ), E k
  let U := fun a : R => (rootSpace H ((identify b B ι m).indexEquiv a).val).toSubmodule
  have hU (a : R) : U a ≤ E (B.height a : ℂ) := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [← grading_height B a]
    exact identify_root b B ι m a x hx _
  have hd : Disjoint (E (j : ℂ)) T :=
    (ad ℂ L (cartan B ι b (grading B))).eigenspaces_iSupIndep.disjoint_biSup
      (by simp : (j : ℂ) ∉ ({(j : ℂ)}ᶜ : Set ℂ))
  symm
  refine eq_of_le_of_inf_le_of_le_sup (iSup_le fun a => ?_)
    (hd.le_bot.trans bot_le) (le_top.trans ?_)
  · have h := hU a.val
    rw [a.property] at h
    exact h
  rw [← LieSubmodule.top_toSubmodule (L := H), ← cartan_sup_iSup_rootSpace_eq_top H,
    LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
  refine sup_le (le_sup_of_le_right (le_iSup₂_of_le 0 ?_ ?_)) (iSup_le fun α => ?_)
  · exact (Int.cast_ne_zero.mpr hj).symm
  · intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [zero_smul]
    let := b.isLieAbelian_cartan
    have hh : cartan B ι b (grading B) ∈ H.toSubmodule := by
      rw [← cartan_range B ι b]
      exact LinearMap.mem_range_self _ _
    exact congrArg Subtype.val
      (LieModule.IsTrivial.trivial (⟨_, hh⟩ : H) (⟨x, hx⟩ : H))
  · rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun hα => ?_
    obtain ⟨a, ha⟩ := (identify b B ι m).indexEquiv.surjective (⟨α, by simpa⟩ : H.root)
    rw [← show ((identify b B ι m).indexEquiv a).val = α from congrArg Subtype.val ha]
    by_cases h : B.height a = j
    · exact le_sup_of_le_left (le_iSup (fun i : {i : R // B.height i = j} => U i.val) ⟨a,h⟩)
    · exact le_sup_of_le_right (le_iSup₂_of_le (B.height a : ℂ)
        (show (B.height a : ℂ) ≠ (j : ℂ) from (Int.cast_injective (α := ℂ)).ne h) (hU a))

include m in
theorem finrank_height (j : ℤ) (hj : j ≠ 0) :
    finrank ℂ ((ad ℂ L (cartan B ι b (grading B))).eigenspace (j : ℂ)) =
      Nat.card {a : R // B.height a = j} := by
  classical
  let := b.isCartanSubalgebra
  let I := {a : R // B.height a = j}
  let := Fintype.ofFinite I
  let f : I → H.root := fun a => (identify b B ι m).indexEquiv a.val
  let U := fun a : I => (rootSpace H (f a).val).toSubmodule
  have hi : iSupIndep U :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace' ℂ H L)).comp
      (Subtype.val_injective.comp ((identify b B ι m).indexEquiv.injective.comp
        Subtype.val_injective))
  have hu (a : I) : finrank ℂ (U a) = 1 :=
    finrank_rootSpace_eq_one (f a).val (H.isNonZero_coe_root (f a))
  rw [eigenspace_eq_rootSpaces B ι b m j hj, Submodule.iSup_eq_range_dfinsupp_lsum U,
    LinearMap.finrank_range_of_inj hi.dfinsupp_lsum_injective]
  exact (finrank_directSum ℂ fun a => ↥(U a)).trans (by simp [hu, Nat.card_eq_fintype_card, I])

include m in
theorem finrank_positive_grade (j : ℕ) (hj : 0 < j) :
    finrank ℂ ((ad ℂ L (cartan B ι b (grading B))).eigenspace (j : ℂ)) =
      Nat.card {a : R // B.height a = (j : ℤ)} := by
  refine Eq.trans ?_ (finrank_height B ι b m j (by omega))
  exact congrArg (fun z : ℂ => finrank ℂ ((ad ℂ L (cartan B ι b (grading B))).eigenspace z))
    (Int.cast_natCast j).symm

end Liu1912.Cartan.Based.Principal

