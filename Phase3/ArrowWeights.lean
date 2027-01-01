module

public import ArrowSplitSquare
public import ArrowBranchSquare
public import CurveIntegralQuotient

/-! Read the comparison on integral weights. At a branch the
vanishing criterion concerns the trace of the weight of a lift.
The lift itself need not be a relation. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target Quadratic Branch FreeAbelianGroup Cartan.Based Cartan.Based.Xmin
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
  {D Q : Type} [AddGroup D] [AddGroup Q] (δ : Words (Integral P) →+ D)
  (ψ : D →+ Q)

theorem ordinary_weights (iD : D ≃+ Words (Fin n)) (q : Q ≃+ Lattice P)
    (step : ∀ m, iD (δ (rename c h m)) = m)
    (comm : ∀ d, (ordinaryQuotient c h spanP).symm (q (ψ d)) =
      Unramified.psi disc T (iD d)) :
    Function.Surjective δ ∧ ∀ m, q (ψ (δ m)) = value P m := by
  constructor
  · intro d
    exact ⟨_, iD.injective (step (iD d))⟩
  · intro m
    obtain ⟨w, rfl⟩ := rename_surjective c h m
    apply (ordinaryQuotient c h spanP).symm.injective
    rw [comm, step, rename_value, ← ordinaryQuotient_psi c h spanP,
      AddEquiv.symm_apply_apply]

variable {Δ : Type} [Group Δ] (η : Δ →* P.Aut) (s : GroupOf η) (b : Branch T)

def TraceFormula (iQ : Q ≃+ b.Q disc) : Prop :=
  ∀ m, (ψ (δ m) = 0 ↔ value P m + value P (translate η s m) = 0) ∧
    ∀ a, iQ (ψ (δ m)) = b.reduce disc a → ∀ x,
      b.orders disc a (rootCharacters c h spanP x) =
        (value P m + value P (translate η s m)) x

theorem reflected_weights (iD : D ≃+ b.Div) (iQ : Q ≃+ b.Q disc)
    (hb : letI := labelAction η c h; ∀ j, s • j = b.s j)
    (step : ∀ m, iD (δ (rename c h m)) = b.push m)
    (comm : ∀ d, iQ (ψ d) = b.psi disc (iD d)) :
    Function.Surjective δ ∧ TraceFormula c h spanP δ ψ η s b iQ := by
  constructor
  · intro d
    obtain ⟨m, hm⟩ := b.onto (iD d)
    exact ⟨_, iD.injective ((step m).trans hm)⟩
  · intro m
    obtain ⟨w, rfl⟩ := rename_surjective c h m
    rw [← translate_rename η c h s b.s hb, ← map_add, ← map_add]
    constructor
    · rw [← iQ.injective.eq_iff, map_zero, comm, step, b.test, rename_zero, map_add]
    · intro a ha x
      rw [comm, step, b.psi_push, b.reduce_eq] at ha
      rw [← ha, b.valuation, rename_value]
      rfl

end Liu1912.Arrow
