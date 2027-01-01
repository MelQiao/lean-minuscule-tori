module

public import ArrowData

/-! Branched places, pp. 384–385. The chart, the involution on the
target and all pullbacks use the one fixed upper parameter. The
order is read in L, even though the point before extension is over K. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Curve Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} {n r : ℕ} [NeZero n] {k : ℤ}
  {ι : Fin r ≃ B.support} {T : Table n r k}
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  (c : Numbered B ι T) (h : T.Checked)
  (he : ∃ δ : Δ, ∀ j, (η δ).indexEquiv (ι j).val = (ι (T.perm j)).val)
  [Finite (GroupOf η)] {X Y : Scheme.{0}}
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (ρ : GroupOf η →* Aut Y) (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)

local notation "F₀" => (Scheme.functionField X)
local notation "H₀" => (Scheme.functionField Y)
local notation "Z₀" => (quotient ρ f hf (Fin n))
local notation "l₀" => (toBase ρ f hf (Fin n))
local notation "E₀" => (Scheme.functionField Z₀)
variable [Algebra X.functionField Y.functionField]
  (agree : algebraMap X.functionField Y.functionField = genericPull f)
  {G A V : Type} [CommRing G] [HopfAlgebra X.functionField G]
  [CommRing A] [HopfAlgebra X.functionField A] [IsCocomm X.functionField A]
  [AddCommGroup V] [Module X.functionField V]
  (C : Centralizer X.functionField G A V)
  (J : C.Normalization Y.functionField (P.rootSpan ℤ))
  {S : Type} [CommRing S] [Algebra X.functionField S]
  (W : WeilModel η c h he ρ f hf S) (μ : A →ₐ[X.functionField] S)

variable (spanP : Function.Surjective (value P)) (π : X ⟶ Spec (.of ℂ))
  [LocallyOfFiniteType π] (y : Y) (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)

local notation "δ" => (integralDivisor η c h ρ f hf y rfl)
variable (s : GroupOf η) (b : Branch T) (hb : letI := labelAction η c h; ∀ j, s • j = b.s j)

local notation "χ₀" => (rootCharacters c h spanP)

def BranchConclusion : Prop :=
  letI := LocallyOfFiniteType.isLocallyNoetherian π
  letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  letI := labelAction η c h
  letI := transitive η c h he
  letI := quotient_integral ρ f hf (Fin n)
  letI := toBase_surjective ρ f hf (Fin n)
  letI := (genericPull l₀).toAlgebra
  letI := toBase_finite ρ f hf (Fin n)
  letI := CurveFibre.finite_support l₀ (x := f y)
  letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
  letI := Algebra.compHom L (algebraMap F₀ K)
  letI : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  ∃ v : H₀ →ₐ[F₀] L, v.toRingHom = expansion dc ∧
    ∃ (H : Reflected ρ f hf (Fin n) y π d dc s)
      (D : Presentation ρ f hf (Fin n) y dc K (K ⊗[F₀] E₀)),
      Generic f ρ hf y K dc D ∧ (∀ D', Generic f ρ hf y K dc D' → D' = D) ∧
      Nonempty (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O) ∧
      (∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
        [Algebra F₀ Ω] [@IsScalarTower F₀ K Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
        [@IsScalarTower F₀ L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul],
        ReadsAll W J.split (labelled c h) μ C v D.σ Ω) ∧
      let e := branchSplit J.split v χ₀
      ∃ act : ∀ χ, tau (K ⊗[F₀] A) (e (mon _ χ)) = e (mon _ (b.act χ)),
        let tor := ramified (A := K ⊗[F₀] A) e act
        (∃ R₀ : Source b (K ⊗[F₀] S),
          (∀ j, R₀.split (mon _ (of j)) = (W.ramified.coordinate (D.σ j)).val) ∧
          ∃ Z : Transfer tor R₀, Z.phi = Algebra.TensorProduct.map (AlgHom.id K K) μ ∧ Z.Result) ∧
        ∀ {Ω : Type} [Field Ω] [Algebra L Ω] [Algebra K Ω] [@IsScalarTower K L Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul]
          (Bv : ValuationSubring Ω) (hB : Dominates Bv) (w : (∀ z : CurveFibre.Points l₀ (f y), completedAt z.val ≃+* O)),
          let a := C.ramifiedAt Bv hB e act
          Compared W μ C Bv D.e w (equivOfEquiv (H.points b hb)).symm a
            (b.psi disc) ((value P).ker.map δ) ∧
          ∀ ψ, Induced W μ C Bv D.e w ψ →
            Function.Surjective δ ∧ TraceFormula c h spanP δ ψ η s b a ∧
            ∀ m p, ψ (δ m) = C.classOf K Bv p → ∀ x,
              b.orders disc (tor.identify (C.rational K p)) (χ₀ x) =
                (value P m + value P (translate η s m)) x

include hb in
theorem finish_ramified (simple : ∀ i, Frame T (T.s i))
    (ready : Prepared η c h he ρ f hf agree C J W μ)
    (src : letI := labelAction η c h
      letI := transitive η c h he
      ∃ H : Reflected ρ f hf (Fin n) y π d dc s, RamifiedWeil π f ρ hf y b hb H)
    (target : letI := LocallyOfFiniteType.isLocallyNoetherian π
      letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
      RamifiedMatch c h spanP f C J d dc b) :
    BranchConclusion η c h he ρ f hf C J W μ spanP π y d dc s b hb := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := labelAction η c h
  have := transitive η c h he
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  let _ := (genericPull l₀).toAlgebra
  have := toBase_finite ρ f hf (Fin n)
  have := CurveFibre.finite_support l₀ (x := f y)
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := Algebra.compHom L (algebraMap F₀ K)
  have : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  obtain ⟨H, _, D, hD, uniq, allW⟩ := src
  obtain ⟨R₀, hR, gen, _⟩ := allW S W
  obtain ⟨v, hv, act, _⟩ := target
  obtain ⟨_, law, prod⟩ := ready
  choose w₀ _ using H.discs
  have read (j : Fin n) a z :
      D.σ j (a ⊗ₜ[F₀] z) = algebraMap K L a * v ((genericSheet (n := n) ρ f hf agree) j z) := by
    change _ = _ * v.toRingHom _
    rw [hv]
    exact hD j a z
  have pair (j) (x) : labelled c h j x = Liu1912.evaluate j (χ₀ x) :=
    (character_pairing c h spanP x j).symm
  refine ⟨v, hv, H, D, hD, uniq, ⟨w₀⟩, ?_, act, ?_, ?_⟩
  · intro Ω _ _ _ _ _ _ _
    exact reads_all (Ω := Ω) W J.split _ _ μ prod C v D.σ read
  · obtain ⟨Z, hZ⟩ := gives_transfer W J.split _ _ μ prod v χ₀ pair D.σ read R₀ gen act
    exact ⟨R₀, hR, Z, hZ, Z.assemble simple⟩
  intro Ω _ _ _ _ Bv hB w a
  have result := ramified_compare W J.split _ _ μ prod v χ₀ pair act C H hb D read
    w R₀ hR gen Bv hB law simple
  rw [integral_rel_image]
  refine ⟨result, fun ψ hψ => ?_⟩
  have step (m) : (equivOfEquiv (H.points b hb)).symm (δ (rename c h m)) = b.push m := by
    rw [integral_divisor, H.divisors]
  obtain ⟨surj, trace⟩ := reflected_weights c h spanP δ ψ η s b _ a hb step (result.2.2.2.2 ψ hψ).1
  refine ⟨surj, trace, ?_⟩
  intro m p hp x
  exact (trace m).2 _ ((congrArg a hp).trans (C.ramified_class Bv hB _ act p)) x

end Liu1912.Cartan.Based.Xmin
