module

public import TargetAnchor
public import TargetJoint

/-! The ordinary letter in Proposition 19.13, p. 384.
First map the prescribed function by μ and take its class. Only then
appeal to the defining descent identity of a candidate ψ. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Target Quadratic Branch Coalgebra
open scoped TensorProduct
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (spanP : Function.Surjective (value P))
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal Curve

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {H : Type} [Group H] [Finite H] (ρ : H →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  [MulAction H (Fin n)] [MulAction.IsPretransitive H (Fin n)]
  [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)

variable [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]
  {S : Type} [CommRing S] [Algebra X.functionField S] (μ : A →ₐ[X.functionField] S)
open CurveFibre WithConv FreeAbelianGroup

section
variable [Algebra X.functionField L] (v : Y.functionField →ₐ[X.functionField] L)
  (law : ByLabel ρ f hf J.split (labelled c h))
  [IsLocallyNoetherian Y] {y : Y} {dc : completedAt y ≃+* O}
  (hv : v.toRingHom = expansion dc) {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  (D : Ordinary ρ f hf (Fin n) y π d dc)
  [Finite (CurveFibre.Points (toBase ρ f hf (Fin n)) (f y))]
  {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω) (hB : Dominates Bv)

local notation "lab" => CurveQuotient.atLabel ρ f hf y
local notation "readQ" => ordinaryAt c h spanP C Bv hB (specialize v J.split)

/-- Evaluate the given generic arrow on an ordinary point. -/
def imageOf (q : S →ₐ[F₀] L) : C.Local L :=
  Additive.ofMul (C.includePoint L (toConv (q.comp μ)))

include law hv D in
omit [IsCocomm X.functionField A] [Finite (CurveFibre.Points (toBase ρ f hf (Fin n)) (f y))] in
theorem image_on_axis :
    letI := (genericPull l₀).toAlgebra
    ∀ (W : CurveWeilBase.Model F₀ S E₀) (i : Fin n),
      SendsOne c h ρ f hf agree C J μ W i →
      ∀ P₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀),
      Generic f ρ hf y L dc P₀ →
      ∀ (j : Fin n) (q : S →ₐ[F₀] L) (z : U),
      P₀.σ j (weilUnit W q).val = z.toMul.val →
      (∀ k, k ≠ j → P₀.σ k (weilUnit W q).val = 1) →
      imageOf C μ q = axisAt C (specialize v J.split) (integralLabels c h j).val z := by
  let _ := (genericPull l₀).toAlgebra
  intro W i sends P₀ hP j q z main rest
  apply Additive.toMul.injective
  apply (C.includePoint L).symm.injective
  change (C.includePoint L).symm (C.includePoint L (toConv (q.comp μ))) = _
  rw [MulEquiv.symm_apply_apply]
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  have he := single_image c h ρ f hf agree C J μ v law hv D W i sends P₀ hP j q z main rest a
  exact he.trans (axis_generic C J v (integralLabels c h j).val z a).symm

include law hv D in
theorem prescribed_class :
    letI := (genericPull l₀).toAlgebra
    ∀ (W : CurveWeilBase.Model F₀ S E₀) (i : Fin n),
      SendsOne c h ρ f hf agree C J μ W i →
      ∀ P₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀),
      Generic f ρ hf y L dc P₀ →
      ∀ (j : Fin n) (t : completedAt (lab j).val), Irreducible t →
      ∃ a : Functions l₀ (f y), Test l₀ (lab j) a ∧ a (lab j) = t ∧
        ∃ q : S →ₐ[F₀] L, P₀.e (weilUnit W q).val = regular l₀ (f y) a ∧
          (∀ w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O,
            CurveFibre.valuation P₀.e w (weilUnit W q) = of (lab j)) ∧
          readQ (C.classOf L Bv (imageOf C μ q)) = (integralLabels c h j).val := by
  let _ := (genericPull l₀).toAlgebra
  intro W i sends P₀ hP j t ht
  obtain ⟨a, ha, hat, q, ⟨hq, _, order, rest⟩, _⟩ := exact_ordinary_parameter W D P₀ j t ht
  refine ⟨a, ha, hat, q, hq, ?_, ?_⟩
  · intro w
    obtain ⟨u, hu, val⟩ := valuation_test P₀.e w ha
    have he : weilUnit W q = u := Units.ext (P₀.e.injective (hq.trans hu.symm))
    rwa [he]
  · let z : U := Additive.ofMul (Units.map (P₀.σ j).toRingHom.toMonoidHom (weilUnit W q))
    have hq' := image_on_axis c h ρ f hf agree C J μ v law hv D W i sends P₀ hP j q z rfl rest
    rw [hq']
    exact ordinary_letter c h spanP C Bv hB (specialize v J.split) j z order

include law hv D in
theorem ordinary_psi_letter :
    letI := (genericPull l₀).toAlgebra
    ∀ (W : CurveWeilBase.Model F₀ S E₀) (i : Fin n),
      SendsOne c h ρ f hf agree C J μ W i →
      ∀ P₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀),
      Generic f ρ hf y L dc P₀ →
      ∀ (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)
        (ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q L Bv),
      (∀ q, ψ (CurveFibre.valuation P₀.e w (weilUnit W q)) = C.classOf L Bv (imageOf C μ q)) →
      ∀ j, readQ (ψ (of (lab j))) = (integralLabels c h j).val := by
  let _ := (genericPull l₀).toAlgebra
  intro W i sends P₀ hP w ψ desc j
  obtain ⟨_, _, _, q, _, val, image⟩ :=
    prescribed_class c h spanP ρ f hf agree C J μ v law hv D Bv hB W i sends P₀ hP
      j _ (PowerSeries.irreducible_X.map (w (lab j)).symm)
  rw [← val w, desc]
  exact image

end

variable (law : ByLabel ρ f hf J.split (labelled c h))
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (U₀ : X.Opens) (simple : Fin r → H)
  (y : Y) (t : completedAt (f y))

include law in
/-- Apply the two comparisons to the very same ordinary place.
The premise about ψ is its representative identity, with no prescribed
values on generators. Its existence is a separate descent problem. -/
theorem ordinary_at_joint (joint : Joint c h spanP ρ f hf C J π U₀ simple (f y) t)
    (hu : f y ∈ U₀) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l₀ (x := f y)
    letI := (genericPull l₀).toAlgebra
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
      ComplexDisc π (f y) d ∧ d t = PowerSeries.X ∧ ComplexDisc (f ≫ π) y dc ∧
      dc (completedPull f rfl t) = PowerSeries.X ∧
      letI := (expansion d).toAlgebra
      ∃ (v : H₀ →ₐ[F₀] L) (P₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀)),
        v.toRingHom = expansion dc ∧ Generic f ρ hf y L dc P₀ ∧ OrdinaryTarget c h C J v ∧
        ∀ (W : CurveWeilBase.Model F₀ S E₀) (i : Fin n),
        SendsOne c h ρ f hf agree C J μ W i →
        ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω) (hB : Dominates Bv)
          (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)
          (ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q L Bv),
        (∀ q, ψ (CurveFibre.valuation P₀.e w (weilUnit W q)) = C.classOf L Bv (imageOf C μ q)) →
        ∀ j, ordinaryAt c h spanP C Bv hB (specialize v J.split)
          (ψ (of (CurveQuotient.atLabel ρ f hf y j))) = (integralLabels c h j).val := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l₀ (x := f y)
  let _ := (genericPull l₀).toAlgebra
  obtain ⟨d, ⟨hd, ht, allY⟩, _⟩ := joint
  obtain ⟨dc, hc, hx, ⟨D, src⟩, target⟩ := (allY y rfl).1 hu
  let _ := (expansion d).toAlgebra
  obtain ⟨v, hv, ord⟩ := target
  obtain ⟨P₀, hP, _⟩ := src.2
  refine ⟨d, dc, hd, ht, hc, hx, v, P₀, hv, hP, ord, ?_⟩
  intro W i hi Ω _ _ Bv hB
  exact ordinary_psi_letter c h spanP ρ f hf agree C J μ v law hv D Bv hB W i hi P₀ hP

end Liu1912.Cartan.Based.Xmin
