module

public import CurveResult
public import CurveWeilField
public import CurveWeilEvaluation

/-! Specialize the geometric comparisons to a model over the global field.
The ramified chart is tested on each generic projection. For an ordinary
point the functor of units is split on every local test algebra. -/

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

local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)

include hx ht in
set_option maxHeartbeats 2500000 in
theorem RegularPart.ramified_global_source (b : Branch T) (s : G)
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
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra F₀ R),
      Nonempty (CurveWeilBase.Model F₀ R E₀)) ∧
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O)
      (H : Reflected ρ f hf (Fin n) y π d dc s),
      BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
      letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
      letI := Algebra.compHom L (algebraMap F₀ K)
      letI : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
      ∃ P : Presentation ρ f hf (Fin n) y dc K EK,
        Generic f ρ hf y K dc P ∧
        ∀ (R : Type) [CommRing R] [Algebra F₀ R] (W : CurveWeilBase.Model F₀ R E₀),
        ∃ S : Source b (K ⊗[F₀] R),
        (∀ j, Algebra.TensorProduct.cancelBaseChange F₀ K L L R
          (S.split (mon _ (FreeAbelianGroup.of j))) =
          Algebra.TensorProduct.map ((AlgHom.liftEquiv F₀ K E₀ L).symm (P.σ j))
            (AlgHom.id F₀ R) W.universal.val) ∧
        ∀ v : ∀ z : Points l (f y), completedAt z.val ≃+* O,
          let pt := fun q : R →ₐ[F₀] K => Units.mapEquiv
            (Algebra.TensorProduct.comm F₀ E₀ K).toMulEquiv
              (CurveWeilBase.push F₀ q W.universal)
          Function.Surjective (fun q => valuation P.e v (pt q)) ∧
          ∀ q j, ord (S.tuple (AlgHom.liftEquiv F₀ K R K q) j) = b.pullOrder
            ((equivOfEquiv (H.points b hs)).symm (valuation P.e v (pt q))) j := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  obtain ⟨d, dc, _, H, C, _, _, _, _, _, _, rest⟩ :=
    reg.ramified_comparison π hdim hdimY hf y hx t ht b s h hs
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := Algebra.compHom L (algebraMap F₀ K)
  have : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
  obtain ⟨P, hp, _, _, hs'⟩ := rest
  refine ⟨CurveWeilBase.exists_global l, d, dc, H, C, P, hp, ?_⟩
  intro R _ _ W
  obtain ⟨S, hS, _, hv⟩ := hs' _ W.ramified
  refine ⟨S, ?_, ?_⟩
  · intro j
    rw [hS, W.ramified_coordinate]
  · intro v
    dsimp only
    constructor
    · exact (valuation_onto P.e v).comp
        ((Units.mapEquiv (Algebra.TensorProduct.comm F₀ E₀ K).toMulEquiv).surjective.comp
          (W.represents K).surjective)
    · intro q j
      rw [(hv v).2, W.ramified_points, Equiv.symm_apply_apply]

include hx ht in
set_option maxHeartbeats 2500000 in
theorem RegularPart.ordinary_global_source (h : ∀ g, (ρ g).asIso.hom y = y → g = 1) :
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
    ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
      OrdinaryChart π f y t d dc ∧
      letI := (expansion d).toAlgebra
      ∃ P : Presentation ρ f hf (Fin n) y dc L EL,
        Generic f ρ hf y L dc P ∧
        letI : CommRing EL := inferInstance
        letI : Algebra L EL := inferInstance
        ∀ (D : Type) [CommRing D] [Algebra L D],
          letI := Algebra.compHom D (algebraMap F₀ L)
          letI : IsScalarTower F₀ L D := IsScalarTower.of_algebraMap_eq' rfl
          Function.Bijective (fun (a : (E₀ ⊗[F₀] D)ˣ) (j : Fin n) =>
            Units.map (splitProjection P.σ D j).toRingHom.toMonoidHom
              (CurveWeilBase.units F₀ L E₀ D a)) := by
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  have := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  obtain ⟨d, dc, _, C, _, _, _, rest⟩ :=
    reg.ordinary_comparison (n := n) π hdim hdimY hf y hx t ht h
  let _ := (expansion d).toAlgebra
  obtain ⟨P, hp, _, _, _, hd⟩ := rest
  refine ⟨d, dc, C, P, hp, ?_⟩
  intro D _ _
  let _ := Algebra.compHom D (algebraMap F₀ L)
  have : IsScalarTower F₀ L D := IsScalarTower.of_algebraMap_eq' rfl
  exact CurveWeilBase.ordinary_bijective P.σ D (hd D)

end Liu1912.CurveScheme
