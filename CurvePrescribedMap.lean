module

public import CurvePrescribed

/-! Use the same unique generic presentation for every prescribed
test, including over any global affine model of the Weil restriction. -/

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
  {π : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType π] {f : Y ⟶ X}
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y}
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

theorem RamifiedWeil.prescribed
    {J : Reflected ρ f hf (Fin n) y π d dc s}
    (H : RamifiedWeil π f ρ hf y b hs J) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    ∃! P : Presentation ρ f hf (Fin n) y dc K EK,
      Generic f ρ hf y K dc P ∧
      ∀ (R : Type) [CommRing R] [Algebra F₀ R] (W : CurveWeilBase.Model F₀ R E₀),
        ∀ j, ∀ t : completedAt (atLabel ρ f hf y j).val,
          Irreducible t → Prescribed W P j t := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian π
  let _ := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := quotient_integral ρ f hf (Fin n)
  let _ := toBase_surjective ρ f hf (Fin n)
  let _ := toBase_finite ρ f hf (Fin n)
  let _ := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  obtain ⟨-, P, gen, uniq, _⟩ := H
  choose v _ using J.discs
  exact ⟨P, ⟨gen, fun _ _ _ W => prescribed_at W P v⟩, fun Q hQ => uniq Q hQ.1⟩

theorem OrdinaryWeil.prescribed
    {J : Ordinary ρ f hf (Fin n) y π d dc}
    (H : OrdinaryWeil π f ρ hf y J) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := toBase_finite ρ f hf (Fin n)
    letI := finite_support l (x := f y)
    letI := (genericPull l).toAlgebra
    letI := (expansion d).toAlgebra
    ∃! P : Presentation ρ f hf (Fin n) y dc L EL,
      Generic f ρ hf y L dc P ∧
      ∀ (R : Type) [CommRing R] [Algebra F₀ R] (W : CurveWeilBase.Model F₀ R E₀),
        ∀ j, ∀ t : completedAt (atLabel ρ f hf y j).val,
          Irreducible t → Prescribed W P j t := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian π
  let _ := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  let _ := quotient_integral ρ f hf (Fin n)
  let _ := toBase_surjective ρ f hf (Fin n)
  let _ := toBase_finite ρ f hf (Fin n)
  let _ := finite_support l (x := f y)
  let _ := (genericPull l).toAlgebra
  let _ := (expansion d).toAlgebra
  obtain ⟨-, P, gen, uniq, _⟩ := H
  choose v _ using J.discs
  exact ⟨P, ⟨gen, fun _ _ _ W => prescribed_at W P v⟩, fun Q hQ => uniq Q hQ.1⟩

end

end Liu1912.CurveScheme.FixedBase

