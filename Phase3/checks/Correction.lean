module

public import ArrowRebase

/-! Liu v3, pp. 384–385. Extract a *single* correcting pair at the chosen
branch from the integral root datum. Given the geometric trace criterion,
the correction preserves the divisor, works for every lift, and does not
invoke (19.12) or the kernel calculation of the coordinate model. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch FreeAbelianGroup Arrow
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)

include c h in
theorem correcting_pair (hl : T.LocalData) (a : R) :
    ∃ (β : R) (u : Integral P),
      P.pairingIn ℤ β a = -1 ∧ u.val (P.rootSpanMem ℤ a) = 1 := by
  have step (j i : R) (ih : ∃ (β : R) (u : Integral P),
      P.pairingIn ℤ β i = -1 ∧ u.val (P.rootSpanMem ℤ i) = 1) :
      ∃ (β : R) (u : Integral P), P.pairingIn ℤ β (P.reflectionPerm j i) = -1 ∧
        u.val (P.rootSpanMem ℤ (P.reflectionPerm j i)) = 1 := by
    obtain ⟨β, u, hβ, hu⟩ := ih
    refine ⟨P.reflectionPerm j β, RootPairing.Equiv.reflection P j • u, ?_, ?_⟩
    · rw [P.pairingIn_reflectionPerm, P.reflectionPerm_involutive, hβ]
    · have e : rootAction (RootPairing.Equiv.reflection P j) (P.rootSpanMem ℤ i) =
          P.rootSpanMem ℤ (P.reflectionPerm j i) :=
        rootAction_apply _ _
      rw [← e, integral_smul, hu]
  apply RootPairing.Base.induction_reflect (b := B) a
  · exact fun j ih => step j j ih
  · intro j hj
    obtain ⟨i, hi⟩ := ι.surjective ⟨j, hj⟩
    obtain ⟨l, hl⟩ := hl.neighbour i
    rw [← show (ι i).val = j from congrArg Subtype.val hi]
    refine ⟨(ι l).val, integralLabels c h (T.base i), ?_, ?_⟩
    · have ax : axis k i = k • axis 1 i := by
        funext v
        by_cases hv : v = i <;> simp [axis, hv]
      rw [ax, map_zsmul, zsmul_eq_mul, Int.cast_id] at hl
      rw [c]
      exact mul_left_cancel₀ T.nonzero (hl.trans (mul_neg_one k).symm)
    · rw [integral_label]
      have e := T.step i (T.base i) i
      rw [T.basis, axis, ite_eq_left rfl] at e
      exact mul_right_cancel₀ T.nonzero (e.symm.trans (one_mul k).symm)
  · exact fun j k ih _ => step k j ih

omit [P.IsRootSystem] [Fintype R] [P.IsReduced] in
include B in
theorem reflected_value (a : R) (m : Words (Integral P)) :
    value P m - value P (translate η (mirror (embed η) a) m) =
      value P m (P.rootSpanMem ℤ a) • P.coroot'In ℤ a := by
  apply roots_ext B
  intro b
  have e : P.rootSpanMem ℤ (P.reflectionPerm a b) =
      P.rootSpanMem ℤ b - P.pairingIn ℤ b a • P.rootSpanMem ℤ a := by
    apply Subtype.ext
    change P.root (P.reflectionPerm a b) = P.root b - P.pairingIn ℤ b a • P.root a
    rw [P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ]
  have idx : (symmetries η (mirror (embed η) a)).indexEquiv b = P.reflectionPerm a b :=
    mirror_index η a b
  rw [translate_value, ← map_inv, mirror_inv, LinearMap.sub_apply, LinearMap.comp_apply,
    rootAction_apply, idx, e, map_sub, map_zsmul, sub_sub_cancel, LinearMap.smul_apply,
    RootPairing.coroot'In_rootSpanMem_eq_pairingIn]
  simp only [zsmul_eq_mul, Int.cast_id, mul_comm]

variable [Finite (GroupOf η)] {X Y : Scheme.{0}} (ρ : GroupOf η →* Aut Y)
  (f : Y ⟶ X) [IsAffineHom f] (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) (a : R) (hy : (ρ (mirror (embed η) a)).asIso.hom y = y)

local notation "sₐ" => (mirror (embed η) a)
local notation "δ" => (integralDivisor η c h ρ f hf y rfl)
local notation "Dₓ" => Words (CurveFibre.Points (toBase ρ f hf (Fin n)) (f y))

include hy in
theorem correct_lift (hl : T.LocalData) (spanP : Function.Surjective (value P)) :
    letI := labelAction η c h
    ∃ (β : R) (u : Integral P),
      P.pairingIn ℤ β a = -1 ∧ u.val (P.rootSpanMem ℤ a) = 1 ∧
      let d := of u - translate η sₐ (of u)
      δ d = 0 ∧ value P d = P.coroot'In ℤ a ∧
      ∀ {Q : Type} [AddGroup Q] (ψ : Dₓ →+ Q) (b : Branch T) (q : Q ≃+ b.Q disc),
        TraceFormula c h spanP δ ψ η sₐ b q →
        ∀ m, let z := -(value P m (P.rootSpanMem ℤ β))
             δ (m - z • d) = δ m ∧
             (ψ (δ m) = 0 ↔ value P (m - z • d) = 0) ∧
             (ψ (δ m) = 0 → value P m (P.rootSpanMem ℤ a) = z + z ∧
               value P m = z • P.coroot'In ℤ a) ∧
             ∀ k : ℤ, value P (m - k • d) = 0 → k = z := by
  let _ := labelAction η c h
  obtain ⟨β, u, hβ, hu⟩ := correcting_pair c h hl a
  let d := of u - translate η sₐ (of u)
  have hd : δ d = 0 := by
    dsimp only [d]
    rw [map_sub, sub_eq_zero]
    exact move_word η c h ρ f hf (y := y) (z := y) rfl sₐ hy (of u)
  have hv : value P d = P.coroot'In ℤ a := by
    dsimp only [d]
    rw [map_sub, reflected_value (B := B), value, lift_apply_of, hu, one_smul]
  refine ⟨β, u, hβ, hu, hd, hv, ?_⟩
  intro Q _ ψ b q trace m
  let z := -(value P m (P.rootSpanMem ℤ β))
  have fix (k : ℤ) : value P (m - k • d) = 0 ↔ value P m = k • P.coroot'In ℤ a := by
    rw [map_sub, map_zsmul, hv, sub_eq_zero]
  have rule {k : ℤ} (h : value P m = k • P.coroot'In ℤ a) :
      value P m (P.rootSpanMem ℤ a) = k + k := by
    rw [h, LinearMap.smul_apply, RootPairing.coroot'In_rootSpanMem_eq_pairingIn,
      RootPairing.pairingIn_same, zsmul_eq_mul, Int.cast_id]
    omega
  have eq := reflected_value (B := B) η a m
  have iff : ψ (δ m) = 0 ↔ value P m = z • P.coroot'In ℤ a := by
    rw [(trace m).1]
    constructor
    · intro hn
      rw [eq_neg_of_add_eq_zero_right hn, sub_neg_eq_add] at eq
      have ev := DFunLike.congr_fun eq (P.rootSpanMem ℤ β)
      rw [LinearMap.add_apply, LinearMap.smul_apply,
        RootPairing.coroot'In_rootSpanMem_eq_pairingIn, hβ, zsmul_eq_mul, Int.cast_id] at ev
      have two : value P m (P.rootSpanMem ℤ a) = z + z := by
        dsimp [z]
        omega
      rw [two, add_smul] at eq
      apply roots_ext B
      intro i
      have e := DFunLike.congr_fun eq (P.rootSpanMem ℤ i)
      rw [LinearMap.add_apply, LinearMap.add_apply] at e
      omega
    · intro hw
      rw [rule hw, add_smul, ← hw] at eq
      have e := (sub_eq_iff_eq_add.mp eq).symm
      rw [add_assoc] at e
      exact add_left_cancel (e.trans (add_zero _).symm)
  refine ⟨by rw [map_sub, map_zsmul, hd, smul_zero, sub_zero],
    iff.trans (fix z).symm, fun e => ⟨rule (iff.mp e), iff.mp e⟩, ?_⟩
  intro k he
  have hw := (fix k).mp he
  change k = z
  dsimp [z]
  rw [hw, LinearMap.smul_apply, RootPairing.coroot'In_rootSpanMem_eq_pairingIn,
    hβ, zsmul_eq_mul, Int.cast_id]
  omega

/-- Apply the correction using just the two outputs of reflected_weights.
No membership hypothesis on the chosen lift is required. -/
theorem kernel_from_trace (hl : T.LocalData) (spanP : Function.Surjective (value P))
    (branch : ∃ α, ExactInertia ρ y (mirror (embed η) α))
    (s : GroupOf η) (nontrivial : s ≠ 1) (inertia : ExactInertia ρ y s) :
    letI := labelAction η c h
    ∀ {Q : Type} [AddGroup Q] (ψ : Dₓ →+ Q) (b : Branch T) (q : Q ≃+ b.Q disc),
      Function.Surjective δ → TraceFormula c h spanP δ ψ η s b q →
      ψ.ker = (value P).ker.map δ := by
  let _ := labelAction η c h
  obtain ⟨α, hα⟩ := branch
  have fixed := (inertia s).mpr (.inr rfl)
  have eq := ((hα s).mp fixed).resolve_left nontrivial
  subst s
  obtain ⟨β, u, _, _, _, _, fix⟩ := correct_lift η c h ρ f hf y α fixed hl spanP
  intro Q _ ψ b q onto trace
  apply le_antisymm
  · intro p hp
    obtain ⟨m, rfl⟩ := onto p
    obtain ⟨same, criterion, _⟩ := fix ψ b q trace m
    exact ⟨_, criterion.mp hp, same⟩
  · rintro _ ⟨m, hm, rfl⟩
    apply (trace m).1.mpr
    rw [translate_value, AddMonoidHom.mem_ker.mp hm, zero_add]
    rfl

end Liu1912.Cartan.Based.Xmin
