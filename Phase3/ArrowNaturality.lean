module

public import ArrowSquare

/-! Change of the local field presentation. The isomorphism on
points is postcomposition on the coordinate algebra of the centralizer.
It descends to Q after checking the neutral subgroups. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic CurveQuotient
open FreeAbelianGroup
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance 80] groupOver

variable {F E S A : Type} [Field F] [CommRing E] [Algebra F E]
  [CommRing S] [Algebra F S] [CommRing A] [HopfAlgebra F A] [IsCocomm F A]
  (W : Model F S E) (μ : A →ₐ[F] S)
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]
  {D' : Type} [Field D'] [Algebra F D'] (α : D ≃ₐ[F] D')
  {Ω Ω' : Type} [Field Ω] [Algebra D Ω] [Field Ω'] [Algebra D' Ω']
  (B : ValuationSubring Ω) (B' : ValuationSubring Ω')

def changeOfField : GroupAt F A D ≃* GroupAt F A D' where
  toFun := pushPoint α.toAlgHom
  invFun := pushPoint α.symm.toAlgHom
  left_inv _ := WithConv.ext (AlgHom.ext fun _ => α.symm_apply_apply _)
  right_inv _ := WithConv.ext (AlgHom.ext fun _ => α.apply_symm_apply _)
  map_mul' := map_mul _

def movePoint : C.Local D ≃+ C.Local D' :=
  MulEquiv.toAdditive ((C.includePoint D).symm.trans
    ((changeOfField (A := A) α).trans (C.includePoint D')))

omit [IsCocomm F A] in
theorem move_image (q : S →ₐ[F] D) :
    movePoint C α (image μ C q) = image μ C (α.toAlgHom.comp q) := by
  apply Additive.ext
  change C.includePoint D' (changeOfField α ((C.includePoint D).symm (image μ C q).toMul)) = _
  rw [image_point]
  rfl

omit [IsCocomm F A] in
theorem move_ambient (p : C.Local D) (a : G) :
    (movePoint C α p).toMul.val.ofConv a = α (p.toMul.val.ofConv a) := by
  obtain ⟨q, hq⟩ := (C.includePoint D).surjective p.toMul
  have he : p = Additive.ofMul (C.includePoint D q) := Additive.ext hq.symm
  rw [he]
  change (C.includePoint D' (changeOfField α
    ((C.includePoint D).symm (C.includePoint D q)))).val.ofConv a = _
  rw [MulEquiv.symm_apply_apply]
  rfl

variable {I I' : Type} [AddGroup I] [AddGroup I'] (j : I ≃+ I')
  (ψ : I →+ C.Q D B) (ψ' : I' →+ C.Q D' B')

def Compatible : Prop :=
  (C.neutral D B).map (movePoint C α).toAddMonoidHom = C.neutral D' B' ∧
  ∃! t : C.Q D B ≃+ C.Q D' B',
    (∀ p, t (C.classOf D B p) = C.classOf D' B' (movePoint C α p)) ∧
    ∀ d, t (ψ d) = ψ' (j d)

/-- Neutrality is checked on actual representatives using point
surjectivity and the two kernel computations. -/
theorem descend_change (v : (S →ₐ[F] D) → I) (onto : Function.Surjective v)
    (surj : Function.Surjective (fun q : S →ₐ[F] D => image μ C q))
    (hψ : ∀ q, ψ (v q) = C.classOf D B (image μ C q))
    (hψ' : ∀ q, ψ' (j (v q)) = C.classOf D' B' (image μ C (α.toAlgHom.comp q)))
    (same : ∀ d, d ∈ ψ.ker ↔ j d ∈ ψ'.ker) :
    Compatible C α B B' j ψ ψ' := by
  have test (p) : p ∈ C.neutral D B ↔ movePoint C α p ∈ C.neutral D' B' := by
    obtain ⟨q, rfl⟩ := surj p
    have h := same (v q)
    rwa [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hψ, hψ', ← move_image,
      Centralizer.classOf, Centralizer.classOf, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
  have eq : (C.neutral D B).map (movePoint C α).toAddMonoidHom = C.neutral D' B' := by
    apply SetLike.ext
    intro p
    obtain ⟨x, rfl⟩ := (movePoint C α).surjective p
    rw [← test]
    constructor
    · rintro ⟨y, hy, he⟩
      exact (movePoint C α).injective he ▸ hy
    · exact fun h => ⟨x, h, rfl⟩
  let t := QuotientAddGroup.congr _ _ (movePoint C α) eq
  have ht (p) : t (C.classOf D B p) = C.classOf D' B' (movePoint C α p) := rfl
  refine ⟨eq, t, ⟨ht, ?_⟩, ?_⟩
  · intro d
    obtain ⟨q, rfl⟩ := onto d
    rw [hψ, ht, move_image, hψ']
  · intro t' ht'
    apply AddEquiv.ext
    intro a
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk'_surjective (C.neutral D B) a
    exact (ht'.1 p).trans (ht p).symm

end Liu1912.Arrow
