module

public import CurveGeometric
public import CurveTensorGerm
public import CurveMeromorphicMove
public import CurveUnits
public import CurveDenseModel

/-! Liu v3, pp. 371–372 and 383–384. From the geometric cover to the
source of Step 2 in the two local cases. The completed maps,
the puncture, the labelled projections and the normalized orders are
all conclusions. The centralizer torus and its morphism are not inputs. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveQuotient CurveFibre Quadratic Curve
open CurveGlobal FreeAbelianGroup
open scoped TensorProduct Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G]
  {f : Y ⟶ X} {ρ : G →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U)
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) (hx : IsClosed {f y}) (t : completedAt (f y)) (ht : Irreducible t)
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]

local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "EK" => (K ⊗[(Scheme.functionField X)] (Scheme.functionField Z))
local notation "EL" => (L ⊗[(Scheme.functionField X)] (Scheme.functionField Z))

include hx ht in
set_option maxHeartbeats 1800000 in
theorem RegularPart.ramified_comparison (b : Branch T) (s : G)
    (h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s) (hs : ∀ j, s • j = b.s j) :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y)
      (H : Reflected ρ f hf (Fin n) y π d dc s),
      BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
      Irreducible u ∧ dc u = PowerSeries.X ∧ stalkPull f y t = u ^ 2 ∧
      completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
      (∀ a : completedAt y, stalkPull f y t = a ^ 2 → a = u ∨ a = -u) ∧
      (letI := (regular l (f y)).toAlgebra
       IsLocalization.Away (basePull l (f y) t) (Meromorphic l (f y))) ∧
      letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
      ∃ P : Presentation ρ f hf (Fin n) y dc K EK,
        Generic f ρ hf y K dc P ∧ (∀ Q, Generic f ρ hf y K dc Q → Q = P) ∧
        (∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Weil R EK)) ∧
        ∀ (R : Type) [CommRing R] [Algebra K R] (W : Weil R EK), ∃ S : Source b R,
          (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (P.σ j)).val) ∧
          (∀ q j, (S.tuple q j).toMul.val = P.σ j (W.points q).val) ∧
          ∀ v : ∀ z : Points l (f y), completedAt z.val ≃+* O,
            Function.Surjective (fun q => valuation P.e v (W.points q)) ∧
            ∀ q j, ord (S.tuple q j) = b.pullOrder
              ((equivOfEquiv (H.points b hs)).symm (valuation P.e v (W.points q))) j := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  obtain ⟨d, dc, _, C, _, _, _, _, H, A⟩ :=
    reg.ramified_source π hdim hdimY hf y hx t ht b s h hs
  obtain ⟨u, hu, he, hsquare, hneg, huq⟩ := C.square
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  obtain ⟨_, P, hP, huniq, hW, hR⟩ := identify_ramified π f ρ hf y hx A H
  refine ⟨d, dc, u, H, C, hu, he, hsquare, hneg, huq, H.invert ht, P, hP, huniq, hW, ?_⟩
  intro R _ _ W
  obtain ⟨S, hS, hval⟩ := hR R W
  exact ⟨S, hS, hval, fun v => ⟨(valuation_onto P.e v).comp W.points.surjective,
    Presentation.pullOrder H hs P v W S hS⟩⟩


include hx ht in
set_option maxHeartbeats 1800000 in
theorem RegularPart.ordinary_comparison (h : ∀ g, (ρ g).asIso.hom y = y → g = 1) :
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)
      (H : Ordinary ρ f hf (Fin n) y π d dc),
      OrdinaryChart π f y t d dc ∧ Irreducible (stalkPull f y t) ∧
      dc (stalkPull f y t) = PowerSeries.X ∧
      (letI := (regular l (f y)).toAlgebra
       IsLocalization.Away (basePull l (f y) t) (Meromorphic l (f y))) ∧
      letI := (expansion d).toAlgebra
      ∃ P : Presentation ρ f hf (Fin n) y dc L EL,
        Generic f ρ hf y L dc P ∧ (∀ Q, Generic f ρ hf y L dc Q → Q = P) ∧
        Function.Bijective (AlgHom.pi P.σ : EL →ₐ[L] (Fin n → L)) ∧
        (∀ v : ∀ z : Points l (f y), completedAt z.val ≃+* O,
          Function.Surjective (valuation P.e v) ∧
          ∀ (a : ELˣ) j, (P.σ j a.val).order =
            toFinsupp ((equivOfEquiv H.points).symm (valuation P.e v a)) j) ∧
        letI : CommRing EL := inferInstance
        letI : Algebra L EL := inferInstance
        ∀ (R : Type) [CommRing R] [Algebra L R], Function.Bijective
          (fun (a : (EL ⊗[L] R)ˣ) (j : Fin n) =>
            Units.map (splitProjection P.σ R j).toRingHom.toMonoidHom a) := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  obtain ⟨d, dc, C, hi, he, H, A⟩ :=
    reg.ordinary_source (n := n) π hdim hdimY hf y hx t ht h
  let _ := (expansion d).toAlgebra
  obtain ⟨_, P, hP, huniq, hb, hp⟩ := identify_ordinary π f ρ hf y hx A H
  refine ⟨d, dc, H, C, hi, he, H.invert ht, P, hP, huniq, hb, fun v => ⟨valuation_onto P.e v, ?_⟩, hp⟩
  intro a j
  rw [reindex_coeff]
  exact P.ordinary_order v H a j


end Liu1912.CurveScheme
