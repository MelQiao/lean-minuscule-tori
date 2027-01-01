module

public import CurvePrincipalMultiplicity

/-! The positive simultaneous spaces exhaust the centralizer in Set-up 13.1(b)(vii). -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Principal
open Module LieAlgebra LieAlgebra.IsKilling

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]

theorem negative_zero {h e f : L} (hf : ⁅h, f⁆ = -f)
    (hef : ⁅e, f⁆ = (2 : ℂ) • h) {j : ℤ} (hj : j < 0)
    {x : L} (hx : ⁅h, x⁆ = (j : ℂ) • x) (he : ⁅e, x⁆ = 0) : x = 0 := by
  have hup : ⁅-h, f⁆ = f := by rw [neg_lie, hf, neg_neg]
  have hrel : ⁅f, e⁆ = (2 : ℂ) • (-h) := by rw [← lie_skew, hef, smul_neg]
  apply ef_zero hup hrel (show 0 < (-j).toNat by omega)
  · rw [neg_lie, hx, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_smul]
  · rw [he, lie_zero]

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [P.IsRootSystem] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis (Fin r) H)
    [Finite R] [P.IsCrystallographic] [P.IsReduced] [IsKilling ℂ L]
    (m : ∀ i j, P.pairingIn ℤ (ι i).val (ι j).val = b.A i j)

include m

theorem grade_zero_and_span :
    let h := cartan B ι b (grading B)
    grade h 0 = H.toSubmodule ∧ (⨆ j : ℤ, (ad ℂ L h).eigenspace (j : ℂ)) = ⊤ := by
  intro h
  let := b.isCartanSubalgebra
  let := b.isLieAbelian_cartan
  let E := (ad ℂ L h).eigenspace
  let T := ⨆ k ∈ ({(0 : ℂ)}ᶜ : Set ℂ), E k
  let S := ⨆ j : ℤ, E (j : ℂ)
  have hd : Disjoint (E 0) T := (ad ℂ L h).eigenspaces_iSupIndep.disjoint_biSup
    (by simp : (0 : ℂ) ∉ ({0}ᶜ : Set ℂ))
  have le : H.toSubmodule ≤ E 0 := by
    intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    rw [zero_smul]
    have hh : h ∈ H.toSubmodule := by
      rw [← cartan_range B ι b]
      exact LinearMap.mem_range_self _ _
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨_, hh⟩ : H) (⟨x, hx⟩ : H))
  have cover : ⊤ ≤ (H.toSubmodule ⊔ T) ⊓ S := by
    rw [← LieSubmodule.top_toSubmodule (L := H), ← cartan_sup_iSup_rootSpace_eq_top H,
      LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine sup_le (le_inf le_sup_left (le.trans ?_)) (iSup_le fun α => ?_)
    · simpa only [Int.cast_zero] using le_iSup (fun j : ℤ => E (j : ℂ)) 0
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun hα => ?_
    obtain ⟨a, ha⟩ := (identify b B ι m).indexEquiv.surjective (⟨α, by simpa⟩ : H.root)
    rw [← show ((identify b B ι m).indexEquiv a).val = α from congrArg Subtype.val ha]
    have hu : (rootSpace H ((identify b B ι m).indexEquiv a).val).toSubmodule ≤ E (B.height a : ℂ) := by
      intro x hx
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← grading_height B a]
      exact identify_root b B ι m a x hx _
    exact le_inf (le_sup_of_le_right (le_iSup₂_of_le (B.height a : ℂ)
        (show (B.height a : ℂ) ≠ 0 from Int.cast_ne_zero.mpr (B.height_ne_zero a)) hu))
      (le_iSup_of_le (B.height a) hu)
  refine ⟨?_, top_unique (cover.trans inf_le_right)⟩
  rw [grade, Nat.cast_zero]
  symm
  exact eq_of_le_of_inf_le_of_le_sup le (hd.le_bot.trans bot_le)
    (le_top.trans (cover.trans inf_le_left))

theorem part_zero : part B ι b 0 = ⊥ := by
  have dd := (part_complement B ι b m 0).2.1
  have le : H.toSubmodule ≤
      (grade (cartan B ι b (grading B)) (0 + 1)).map (ad ℂ L (lowering b)) := by
    rw [b.coe_cartan_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨-b.e i, ?_, ?_⟩
    · apply Submodule.neg_mem
      apply Module.End.mem_eigenspace_iff.mpr
      change ⁅cartan B ι b (grading B), b.e i⁆ = _
      have e := (simple_brackets B ι b m i (grading B)).1
      simpa only [simple_grade, Nat.zero_add, Nat.cast_one, one_smul] using e
    · change ⁅lowering b, -b.e i⁆ = _
      rw [lie_neg, lie_skew, lower_one]
  exact eq_bot_iff.mpr (le_inf (le_refl _) (inf_le_left.trans
    ((grade_zero_and_span B ι b m).1.le.trans le)) |>.trans dd.le_bot)

theorem ker_raising :
    (ad ℂ L (raising B ι b)).ker = ⨆ j, pieces B ι b j := by
  classical
  let h := cartan B ι b (grading B)
  let e := raising B ι b
  let E := fun j : ℤ => (ad ℂ L h).eigenspace (j : ℂ)
  refine le_antisymm ?_ (iSup_le fun j => inf_le_right)
  intro x hx
  have hall : x ∈ iSup E := by
    rw [show iSup E = ⊤ from (grade_zero_and_span B ι b m).2]
    exact Submodule.mem_top
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hall
  have raised (j : ℤ) : ⁅e, v j⁆ ∈ E (j + 1) := by
    have hy : ⁅h, v j⁆ = (j : ℂ) • v j := Module.End.mem_eigenspace_iff.mp (hv j)
    have he : ⁅h, e⁆ = e := raise_grade B ι b m
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅h, ⁅e, v j⁆⁆ = _
    rw [leibniz_lie, he, hy, lie_smul, Int.cast_add, Int.cast_one, add_smul, one_smul, add_comm]
  have ind : iSupIndep (fun j : ℤ => E (j + 1)) :=
    (ad ℂ L h).eigenspaces_iSupIndep.comp
      ((Int.cast_injective (α := ℂ)).comp (fun _ _ eq => add_right_cancel eq))
  have killed : ∀ j ∈ v.support, ⁅e, v j⁆ = 0 := by
    apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp ind _ _ (fun j _ => raised j)
    rw [← lie_sum]
    exact hx
  change ∑ j ∈ v.support, v j ∈ _
  refine Submodule.sum_mem _ fun j hj => ?_
  have hy : ⁅h, v j⁆ = (j : ℂ) • v j := Module.End.mem_eigenspace_iff.mp (hv j)
  rcases lt_or_ge j 0 with neg|pos
  · exact negative_zero (lower_grade B ι b m) (principal_bracket B ι b) neg hy (killed j hj) ▸
      Submodule.zero_mem _
  have hp : v j ∈ part B ι b j.toNat := by
    rw [part_iff, ← Int.cast_natCast, Int.toNat_of_nonneg pos]
    exact ⟨hy, killed j hj⟩
  have hn : part B ι b j.toNat ≠ ⊥ := by
    intro heq
    rw [heq, Submodule.mem_bot] at hp
    exact Finsupp.mem_support_iff.mp hj hp
  have hj' : 0 < j.toNat := Nat.pos_of_ne_zero fun eq =>
    hn (eq.symm ▸ part_zero B ι b m)
  exact Submodule.mem_iSup_of_mem (⟨j.toNat,hj',hn⟩ : Exponent B ι b) hp

open scoped Classical in
theorem sum_range :
    LinearMap.range (DFinsupp.lsum ℕ fun j => (pieces B ι b j).subtype) =
      (ad ℂ L (raising B ι b)).ker := by
  classical
  rw [← Submodule.iSup_eq_range_dfinsupp_lsum, ker_raising B ι b m]

end Liu1912.Cartan.Based.Principal
