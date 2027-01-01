import PhaseTwo
import TargetPsiLetter

/-! Two downstream checks for Liu v3, Proposition 19.13, Step 2.
Both retain the generic centralizer, normalization and label law.
The ordinary check assumes a generic map with a prescribed value on one
basis cocharacter and a divisor map compatible with representatives. -/

noncomputable section
namespace IndependentPhaseTwo
open Liu1912 Liu1912.Cartan.Based Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient Target Coalgebra
open CurveGlobal Curve Quadratic FreeAbelianGroup CurveFibre
open scoped TensorProduct

set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 80] groupOver
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r m}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked) (hl : T.LocalData)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y V : Scheme.{0}}
  {f : Y ⟶ X} {ρ : GroupOf η →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ α : R, ExactInertia ρ y (mirror (embed η) α))
  (spanP : Function.Surjective (value P))

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)

include hl hi hc hτ branch in
/-- At an ordinary place, evaluate the divisor of any integral combination of labels. -/
theorem words_use :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c h
    letI := transitive η c h he
    letI := quotient_integral ρ f hf (Fin n)
    letI := (genericPull f).toAlgebra
    ∀ {G A D : Type} [CommRing G] [HopfAlgebra X.functionField G]
      [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
      [AddCommGroup D] [Module X.functionField D]
      (C : Centralizer X.functionField G A D)
      (J : C.Normalization Y.functionField (P.rootSpan ℤ)),
      ByLabel ρ f hf J.split (labelled c h) →
      ∀ (y : Y), IsClosed {f y} → ∀ t : completedAt (f y), Irreducible t → f y ∈ U →
      ∀ {S : Type} [CommRing S] [Algebra X.functionField S] (μ : A →ₐ[X.functionField] S),
      letI := toBase_surjective ρ f hf (Fin n)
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
          SendsOne c h ρ f hf rfl C J μ W i →
          ∀ {Ω : Type} [Field Ω] [Algebra L Ω] (Bv : ValuationSubring Ω) (hB : Dominates Bv)
            (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)
            (ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q L Bv),
          (∀ q, ψ (CurveFibre.valuation P₀.e w (weilUnit W q)) = C.classOf L Bv (imageOf C μ q)) →
          ∀ m : Words (Fin n), ordinaryAt c h spanP C Bv hB (specialize v J.split)
            (ψ (CurveQuotient.divisor ρ f hf y rfl m)) = integralValue c h m := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  intro G A D _ _ _ _ _ _ _ C J law y hx t ht hu S _ _ μ
  have := toBase_surjective ρ f hf (Fin n)
  have joint := phase_two η c h hl he reg π hdim hdimY p i hi hc τ hτ hf branch spanP
    C J law (f y) hx t ht
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l₀ (x := f y)
  let _ := (genericPull l₀).toAlgebra
  obtain ⟨d, dc, hd, hdt, hdc, ht', v, P₀, hv, gen, ord, letters⟩ :=
    ordinary_at_joint c h spanP ρ f hf rfl C J μ law π U (walls (embed η) B ι) y t joint hu
  let _ := (expansion d).toAlgebra
  refine ⟨d, dc, hd, hdt, hdc, ht', v, P₀, hv, gen, ord, ?_⟩
  intro W j hj Ω _ _ Bv hB w ψ desc m
  let e := ordinaryAt c h spanP C Bv hB (specialize v J.split)
  refine on_letters ((e.toAddMonoidHom.comp ψ).comp (CurveQuotient.divisor ρ f hf y rfl))
    (integralValue c h) ?_ m
  intro k
  simp only [AddMonoidHom.comp_apply, CurveQuotient.divisor, map_of_apply, integralValue,
    lift_apply_of]
  exact letters W j hj Bv hB w ψ desc k

#check words_use
#print axioms words_use

include hl hi hc hτ branch spanP in
/-- At a branch, use the common algebraic closure to obtain the quotient comparison. -/
theorem branch_use :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c h
    letI := transitive η c h he
    letI := quotient_integral ρ f hf (Fin n)
    letI := (genericPull f).toAlgebra
    ∀ {G A D : Type} [CommRing G] [HopfAlgebra X.functionField G]
      [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
      [AddCommGroup D] [Module X.functionField D]
      (C : Centralizer X.functionField G A D)
      (J : C.Normalization Y.functionField (P.rootSpan ℤ)),
      ByLabel ρ f hf J.split (labelled c h) →
      ∀ (y : Y), IsClosed {f y} → ∀ t : completedAt (f y), Irreducible t → f y ∉ U →
      letI := LocallyOfFiniteType.isLocallyNoetherian π
      letI := closure_instance
      ∃ (d : completedAt (f y) ≃+* O) (b : Branch T) (W : ValuationSubring (AlgebraicClosure L)),
        letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
        Dominates W ∧ d t = PowerSeries.X ∧ Nonempty (C.Q K W ≃+ b.Q disc) := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  intro G A D _ _ _ _ _ _ _ C J law y hx t ht hu
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have joint := phase_two η c h hl he reg π hdim hdimY p i hi hc τ hτ hf branch spanP
    C J law (f y) hx t ht
  obtain ⟨d, ⟨_, ht', allY⟩, _⟩ := joint
  obtain ⟨s, _, _, _, b, _, _, _, _, _, _, _, _, _, target⟩ := (allY y rfl).2 hu
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := Algebra.compHom L (algebraMap X.functionField K)
  have : IsScalarTower X.functionField K L :=
    IsScalarTower.of_algebraMap_eq' (R := X.functionField) (S := K) (A := L) rfl
  have := closure_instance
  obtain ⟨v, _, _, _, quotient⟩ := target
  obtain ⟨W, hW⟩ := exists_dominating (AlgebraicClosure L)
  obtain ⟨iso, _, _⟩ := quotient W hW
  exact ⟨d, b, W, hW, ht', ⟨iso⟩⟩

#check branch_use
#print axioms branch_use

end IndependentPhaseTwo
