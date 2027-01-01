module

public import CurveWeilAt
public import CurveQuotientDesc

/-! The fixed-coordinate Weil comparisons, including the universal
point and the order of each actual pullback. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

section
open AlgebraicGeometry CategoryTheory CurveQuotient CurveFibre Quadratic Curve
open CurveGlobal FreeAbelianGroup
open scoped TensorProduct Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] (f : Y ⟶ X)
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (y : Y) (hx : IsClosed {f y})
  {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
  [MulAction.IsPretransitive G (Fin n)]
  {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {b : Branch T} {s : G} {hs : ∀ i, s • i = b.s i}

local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "EK" => (K ⊗[(Scheme.functionField X)] (Scheme.functionField Z))
local notation "EL" => (L ⊗[(Scheme.functionField X)] (Scheme.functionField Z))

local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)


def RamifiedWeil (b : Branch T) (hs : ∀ i, s • i = b.s i)
    (H : Reflected ρ f hf (Fin n) y π d dc s) : Prop :=
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra F₀ R),
      Nonempty (CurveWeilBase.Model F₀ R E₀)) ∧
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    letI := Algebra.compHom L (algebraMap F₀ K)
    letI : IsScalarTower F₀ K L := IsScalarTower.of_algebraMap_eq' (R := F₀) (S := K) (A := L) rfl
    ∃ P : Presentation ρ f hf (Fin n) y dc K EK,
      Generic f ρ hf y K dc P ∧ (∀ Q, Generic f ρ hf y K dc Q → Q = P) ∧
      ∀ (R : Type) [CommRing R] [Algebra F₀ R] (W : CurveWeilBase.Model F₀ R E₀),
      ∃ S : Source b (K ⊗[F₀] R),
      (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.ramified.coordinate (P.σ j)).val) ∧
      (∀ j, Algebra.TensorProduct.cancelBaseChange F₀ K L L R
        (S.split (mon _ (FreeAbelianGroup.of j))) =
        Algebra.TensorProduct.map ((AlgHom.liftEquiv F₀ K E₀ L).symm (P.σ j))
          (AlgHom.id F₀ R) W.universal.val) ∧
      (∀ q j, (S.tuple q j).toMul.val = P.σ j (W.ramified.points q).val) ∧
      ∀ v : ∀ z : Points l (f y), completedAt z.val ≃+* O,
        let pt := fun q : R →ₐ[F₀] K => Units.mapEquiv
          (Algebra.TensorProduct.comm F₀ E₀ K).toMulEquiv
            (CurveWeilBase.push F₀ q W.universal)
        Function.Surjective (fun q => valuation P.e v (pt q)) ∧
        ∀ q j, ord (S.tuple (AlgHom.liftEquiv F₀ K R K q) j) = b.pullOrder
          ((equivOfEquiv (H.points b hs)).symm (valuation P.e v (pt q))) j

def OrdinaryWeil (H : Ordinary ρ f hf (Fin n) y π d dc) : Prop :=
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra F₀ R),
      Nonempty (CurveWeilBase.Model F₀ R E₀)) ∧
    letI := (expansion d).toAlgebra
    ∃ P : Presentation ρ f hf (Fin n) y dc L EL,
      Generic f ρ hf y L dc P ∧ (∀ Q, Generic f ρ hf y L dc Q → Q = P) ∧
      (∀ (v : ∀ z : Points l (f y), completedAt z.val ≃+* O) (a : ELˣ) j,
        (P.σ j a.val).order = toFinsupp (valuation P.e v a) (H.points j)) ∧
      letI : CommRing EL := inferInstance
      letI : Algebra L EL := inferInstance
      ∀ (D : Type) [CommRing D] [Algebra L D],
        letI := Algebra.compHom D (algebraMap F₀ L)
        letI : IsScalarTower F₀ L D := IsScalarTower.of_algebraMap_eq' rfl
        Function.Bijective (fun (a : (E₀ ⊗[F₀] D)ˣ) (j : Fin n) =>
          Units.map (splitProjection P.σ D j).toRingHom.toMonoidHom
            (CurveWeilBase.units F₀ L E₀ D a))
end

end Liu1912.CurveScheme.FixedBase
