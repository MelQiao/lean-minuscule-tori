module

public import PhaseThree

/-! An explicit use of phase_three on a common algebraic closure.
This extracts the source, the arrow, a dominating valuation and the
map on divisors, retaining the integral statement of (19.12). -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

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
local notation "Ω" => AlgebraicClosure L
open CurveFibre Curve

attribute [local instance 2300] DivisionSemiring.to_moduleIsTorsionFree in
include hl hi hc hτ branch spanP in
theorem over_closure [NeZero r] (simple : ∀ i, Frame T (T.s i)) :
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
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra F₀ S) (W : WeilModel η c h he ρ f hf S)
      (μ : A →ₐ[F₀] S), Specifies η c h he ρ f hf rfl C J W μ ∧
      ∀ (y : Y), IsClosed {f y} → ∀ t : completedAt (f y), Irreducible t →
      letI := toBase_surjective ρ f hf (Fin n)
      letI := LocallyOfFiniteType.isLocallyNoetherian π
      letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
      letI := toBase_finite ρ f hf (Fin n)
      letI := finite_support l₀ (x := f y)
      letI := (genericPull l₀).toAlgebra
      letI := closure_instance
      IsAlgClosure L Ω ∧ IsAlgClosure K Ω ∧
      let δ := integralDivisor η c h ρ f hf y rfl
      ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) (Bv : ValuationSubring Ω),
        Dominates Bv ∧ d t = PowerSeries.X ∧ ComplexDisc π (f y) d ∧
        ComplexDisc (f ≫ π) y dc ∧
        (f y ∈ U →
          letI := (expansion d).toAlgebra
          letI := Algebra.compHom Ω (algebraMap F₀ L)
          letI : IsScalarTower F₀ L Ω := IsScalarTower.of_algebraMap_eq' rfl
          ∃ (D₀ : Presentation ρ f hf (Fin n) y dc L (L ⊗[F₀] E₀))
            (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)
            (ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q L Bv),
            Generic f ρ hf y L dc D₀ ∧ Induced W μ C Bv D₀.e w ψ ∧
            (∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧
              ReadsAll W J.split (labelled c h) μ C v D₀.σ Ω) ∧
            Function.Surjective (image μ C (D := L)) ∧ Function.Surjective ψ ∧
            ψ.ker = (value P).ker.map δ ∧ Function.Surjective δ ∧
            ∃ q : C.Q L Bv ≃+ Lattice P, ∀ m, q (ψ (δ m)) = value P m) ∧
        (f y ∉ U →
          letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
          letI := Algebra.compHom L (algebraMap F₀ K)
          letI : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
          letI := Algebra.compHom Ω (algebraMap F₀ L)
          letI : IsScalarTower F₀ L Ω := IsScalarTower.of_algebraMap_eq' rfl
          letI : @IsScalarTower F₀ K Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
            IsScalarTower.of_algebraMap_eq fun z => by
              rw [IsScalarTower.algebraMap_apply F₀ L Ω, IsScalarTower.algebraMap_apply F₀ K L,
                ← IsScalarTower.algebraMap_apply K L Ω]
          ∃ (D₀ : Presentation ρ f hf (Fin n) y dc K (K ⊗[F₀] E₀))
            (w : ∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)
            (ψ : Words (CurveFibre.Points l₀ (f y)) →+ C.Q K Bv),
            Generic f ρ hf y K dc D₀ ∧ Induced W μ C Bv D₀.e w ψ ∧
            (∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧
              ReadsAll W J.split (labelled c h) μ C v D₀.σ Ω) ∧
            Function.Surjective (image μ C (D := K)) ∧ Function.Surjective ψ ∧
            ψ.ker = (value P).ker.map δ ∧ Function.Surjective δ ∧
            ∃ s : GroupOf η, ExactInertia ρ y s ∧
              ∀ m, ψ (δ m) = 0 ↔ value P m + value P (translate η s m) = 0) := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  let _ := (genericPull f).toAlgebra
  intro G A D _ _ _ _ _ _ _ C J law
  obtain ⟨⟨S, sr, sa, ⟨W⟩⟩, all⟩ :=
    phase_three η c h hl he reg π hdim hdimY p i hi hc τ hτ hf branch spanP simple
  obtain ⟨⟨μ, hμ, _⟩, places⟩ := all C J law W
  refine ⟨S, sr, sa, W, μ, hμ, ?_⟩
  intro y hx t ht
  have := toBase_surjective ρ f hf (Fin n)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l₀ (x := f y)
  let _ := (genericPull l₀).toAlgebra
  have := closure_instance
  refine ⟨inferInstance, common_closure, ?_⟩
  obtain ⟨Bv, hB⟩ := exists_dominating Ω
  obtain ⟨d, ⟨hd, ht', atY⟩, _⟩ := (places μ hμ (f y) hx).2.2.1 t ht
  by_cases hu : f y ∈ U
  · let _ := (expansion d).toAlgebra
    obtain ⟨dc, ⟨hdc, _, _, branchO⟩, _⟩ := (atY y rfl).1 hu
    let _ := Algebra.compHom Ω (algebraMap F₀ L)
    have : IsScalarTower F₀ L Ω := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨v, hv, _, D₀, gen, _, ⟨w⟩, read, result⟩ := branchO
    obtain ⟨⟨_, pointsOnto, _, ⟨ψ, hψ, _⟩, allψ⟩, weights⟩ := result Bv hB w
    obtain ⟨_, onto, ker⟩ := allψ ψ hψ
    obtain ⟨surj, letters, _⟩ := weights ψ hψ
    exact ⟨d, dc, Bv, hB, ht', hd, hdc, fun _ => ⟨D₀, w, ψ, gen, hψ,
      ⟨v, hv, read⟩, pointsOnto, onto, ker, surj,
      ordinaryAt c h spanP C Bv hB (specialize v J.split), letters⟩, fun hn => (hn hu).elim⟩
  · let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
    let _ := Algebra.compHom L (algebraMap F₀ K)
    have : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
    obtain ⟨⟨u, hu'⟩, s, ⟨_, _, e, b, hb, both⟩, _⟩ := (atY y rfl).2 hu
    obtain ⟨_, _, _, dc, ⟨hdc, _, _, branchB⟩, _⟩ := both u hu'
    let _ := Algebra.compHom Ω (algebraMap F₀ L)
    have : IsScalarTower F₀ L Ω := IsScalarTower.of_algebraMap_eq' rfl
    have : @IsScalarTower F₀ K Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun z => by
        rw [IsScalarTower.algebraMap_apply F₀ L Ω, IsScalarTower.algebraMap_apply F₀ K L,
          ← IsScalarTower.algebraMap_apply K L Ω]
    obtain ⟨v, hv, _, D₀, gen, _, ⟨w⟩, read, act, _, result⟩ := branchB
    obtain ⟨⟨_, pointsOnto, _, ⟨ψ, hψ, _⟩, allψ⟩, weights⟩ := result Bv hB w
    obtain ⟨_, onto, ker⟩ := allψ ψ hψ
    obtain ⟨surj, trace, _⟩ := weights ψ hψ
    exact ⟨d, dc, Bv, hB, ht', hd, hdc, fun h' => (hu h').elim, fun _ =>
      ⟨D₀, w, ψ, gen, hψ, ⟨v, hv, read⟩, pointsOnto, onto, ker, surj,
        s, e, fun m => (trace m).1⟩⟩

end Liu1912.Cartan.Based.Xmin
