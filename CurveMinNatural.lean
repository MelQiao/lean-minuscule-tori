module

public import CurveMinIntegral
public import CurveMinPinned

/-! The action on the integral dual is precomposition with the inverse
of the actual action on the root lattice. It agrees with every root
pairing automorphism, including all the diagram automorphisms. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}

def rootAction (g : P.Aut) : P.rootSpan ℤ →ₗ[ℤ] P.rootSpan ℤ :=
  (g.weightMap.restrictScalars ℤ).restrict (by
    intro x hx
    have he : P.rootSpan ℤ ≤ (P.rootSpan ℤ).comap (g.weightMap.restrictScalars ℤ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change g.weightMap (P.root a) ∈ P.rootSpan ℤ
      rw [RootPairing.Hom.root_weightMap_apply]
      exact (P.rootSpanMem ℤ _).property
    exact he hx)

theorem rootAction_apply (g : P.Aut) (a : R) :
    rootAction g (P.rootSpanMem ℤ a) = P.rootSpanMem ℤ (g.indexEquiv a) :=
  Subtype.ext (RootPairing.Hom.root_weightMap_apply _ _ _ _)

theorem rootAction_mul (g h : P.Aut) (x : P.rootSpan ℤ) :
    rootAction (g * h) x = rootAction g (rootAction h x) := rfl

theorem rootAction_one (x : P.rootSpan ℤ) :
    rootAction (1 : P.Aut) x = x := rfl

instance integralAction : MulAction P.Aut (Integral P) where
  smul g f := ⟨f.val.comp (rootAction g⁻¹), by
    constructor
    · intro h
      apply f.property.1
      ext x
      have e := DFunLike.congr_fun h (rootAction g x)
      rw [LinearMap.comp_apply, ← rootAction_mul, inv_mul_cancel, rootAction_one] at e
      exact e
    · intro a
      rw [LinearMap.comp_apply, rootAction_apply]
      exact f.property.2 _⟩
  one_smul f := by
    apply Subtype.ext
    change f.val.comp (rootAction (1 : P.Aut)⁻¹) = f.val
    rw [inv_one]
    rfl
  mul_smul g h f := by
    apply Subtype.ext
    change f.val.comp (rootAction (g * h)⁻¹) = _
    rw [mul_inv_rev]
    rfl

theorem integral_smul (g : P.Aut) (f : Integral P) (x : P.rootSpan ℤ) :
    (g • f).val (rootAction g x) = f.val x := by
  change f.val (rootAction g⁻¹ (rootAction g x)) = _
  rw [← rootAction_mul, inv_mul_cancel, rootAction_one]

variable [P.IsRootSystem] (B : P.Base)

theorem integral_equivariant (g : P.Aut) (f : Integral P) :
    integralEquiv B (g • f) = g • integralEquiv B f := by
  apply Subtype.ext
  apply vector_ext B
  intro a
  obtain ⟨b, rfl⟩ := g.indexEquiv.surjective a
  change P.root' (g.indexEquiv b) (realize B (g • f).val) =
    P.root' (g.indexEquiv b) (g.coweightEquiv.symm (realize B f.val))
  rw [g.root'_coweightEquiv, realize_root, realize_root, ← rootAction_apply, integral_smul]

variable {B} [P.IsCrystallographic] [Fintype R] [P.IsReduced]
    {n r : ℕ} [NeZero n] {k : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r k}
    (c : Numbered B ι T) (h : T.Checked)

def integralLabels : Fin n ≃ Integral P := (labels c h).trans (integralEquiv B).symm

theorem realize_label (t : Fin n) :
    realize B (integralLabels c h t).val = (labels c h t).val :=
  congrArg Subtype.val ((integralEquiv B).apply_symm_apply _)

theorem integral_label (t : Fin n) (i : Fin r) :
    (integralLabels c h t).val (P.rootSpanMem ℤ (ι i).val) = T.label t i := by
  apply Int.cast_injective (α := ℂ)
  rw [← realize_root, realize_label, evaluation]

variable {Δ : Type} [Group Δ] (η : Δ →* P.Aut)

theorem integral_label_equivariant (g : GroupOf η) (t : Fin n) :
    letI := labelAction η c h
    integralLabels c h (g • t) = symmetries η g • integralLabels c h t := by
  let _ := labelAction η c h
  apply (integralEquiv B).injective
  rw [integral_equivariant]
  simp only [integralLabels, Equiv.trans_apply, Equiv.apply_symm_apply, equivariant]

theorem diagram_all (H : Pinned η B) (δ : Δ) (t : Fin n) (i : Fin r) :
    letI := labelAction η c h
    T.label ((SemidirectProduct.inr δ : GroupOf η) • t) (H.nodes ι δ i) = T.label t i := by
  let _ := labelAction η c h
  have rest : symmetries η (SemidirectProduct.inr δ) = η δ :=
    SemidirectProduct.lift_inr _ _ _ _
  rw [← integral_label c h, H.index, integral_label_equivariant, rest, ← rootAction_apply,
    integral_smul, integral_label]

end Liu1912.Cartan.Based.Xmin
