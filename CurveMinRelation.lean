module

public import CurveMinNatural

/-! The scaled coordinates in the original finite calculation give the
same relation subgroup as the integral cocharacter lattice. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open FreeAbelianGroup

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}

theorem row_expand (v : Fin r → ℤ) (i : Fin r) :
    row (T.adj i) i v = ∑ j, v j * T.entry i j := by
  have expand : ∑ j, v j • axis 1 j = v := by
    funext a
    simp [Finset.sum_apply, axis]
  calc
    _ = row (T.adj i) i (∑ j, v j • axis 1 j) := by rw [expand]
    _ = _ := by
      simp only [map_sum, map_zsmul]
      simp only [zsmul_eq_mul, Table.entry, Int.cast_id]

variable [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)

def integralValue : Words (Fin n) →+ Lattice P :=
  lift fun t => (integralLabels c h t).val

def corootSum (ι : Fin r ≃ B.support) : (Fin r → ℤ) →+ Lattice P :=
  combine (fun i => P.coroot'In ℤ (ι i).val)

theorem scaled_label (t : Fin n) :
    k • (integralLabels c h t).val = corootSum ι (T.wt t) := by
  apply B.toWeightBasisInt.ext
  intro a
  obtain ⟨i, rfl⟩ := ι.surjective a
  have e : B.toWeightBasisInt (ι i) = P.rootSpanMem ℤ (ι i).val :=
    Subtype.ext (B.coe_toWeightBasisInt_apply _)
  rw [e]
  change (k • (integralLabels c h t).val) _ =
    (∑ j, T.wt t j • P.coroot'In ℤ (ι j).val) _
  simp only [LinearMap.smul_apply, integral_label, LinearMap.sum_apply,
    RootPairing.coroot'In_rootSpanMem_eq_pairingIn, zsmul_eq_mul, Int.cast_id]
  rw [mul_comm, T.cartan, row_expand]
  exact Finset.sum_congr rfl fun j _ => congrArg (T.wt t j * ·) (c i j).symm

theorem scaled_value (m : Words (Fin n)) :
    k • integralValue c h m = corootSum ι (T.data.value m) := by
  refine on_letters (k • integralValue c h) ((corootSum ι).comp T.data.value) ?_ m
  intro t
  simp only [AddMonoidHom.smul_apply, integralValue, lift_apply_of,
    AddMonoidHom.comp_apply, Data.value_of]
  exact scaled_label c h t

omit [Fintype R] [P.IsReduced] in
theorem corootSum_zero (v : Fin r → ℤ) (e : corootSum ι v = 0) : v = 0 := by
  have hx := congrArg (realize B) e
  change realize B (∑ j, v j • P.coroot'In ℤ (ι j).val) = _ at hx
  simp only [map_sum, map_zsmul, realize_coroot, map_zero, ← B.toCoweightBasis_apply] at hx
  have hi : LinearIndependent ℤ (fun j => B.toCoweightBasis (ι j)) :=
    (B.toCoweightBasis.linearIndependent.comp ι ι.injective).restrict_scalars' ℤ
  exact funext (Fintype.linearIndependent_iff.mp hi v hx)

theorem value_zero_iff (m : Words (Fin n)) :
    integralValue c h m = 0 ↔ T.data.value m = 0 := by
  constructor
  · intro e
    apply corootSum_zero (ι := ι)
    rw [← scaled_value c h, e, smul_zero]
  intro e
  have he := scaled_value c h m
  rw [e, map_zero] at he
  ext x
  have hx := DFunLike.congr_fun he x
  simp only [LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, LinearMap.zero_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left T.nonzero

theorem integral_rel : (integralValue c h).ker = T.data.rel := by
  apply AddSubgroup.ext
  exact fun m => value_zero_iff c h m

end Liu1912.Cartan.Based.Xmin
