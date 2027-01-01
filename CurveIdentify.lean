module

public import CurveCanonical

/-! Local comparison for both kinds of stabilizer. The conclusions
refer only to scheme maps, function fields and the completed points.
No choice of an affine neighbourhood appears in the statements. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveTensor
open Curve Fibre.Affine Quadratic LocalFactors CurveFibre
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

include hx in
set_option maxHeartbeats 1600000 in
theorem identify_ramified (H : RamifiedOn π f ρ hf y b s d dc hs)
    (J : Reflected ρ f hf (Fin n) y π d dc s) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := (genericPull l).toAlgebra
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    (expansion dc).comp (genericPull f) = (algebraMap K L).comp (algebraMap X.functionField K) ∧
    ∃ P : Presentation ρ f hf (Fin n) y dc K EK,
      Generic f ρ hf y K dc P ∧
      (∀ Q, Generic f ρ hf y K dc Q → Q = P) ∧
      (∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Weil R EK)) ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (W : Weil R EK), ∃ S : Source b R,
        (∀ j, S.split (mon _ (FreeAbelianGroup.of j)) = (W.coordinate (P.σ j)).val) ∧
        ∀ (q : R →ₐ[K] K) j, (S.tuple q j).toMul.val = P.σ j (W.points q).val := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := nonempty_preimage f U
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull l).toAlgebra
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hm', hg, ha, hb, hW, M, σ, _, hpure, hformal, hS⟩ :=
    ramified π f ρ hf y hU hy H
  let _ := quadraticScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
  have := quadratic_tower hU ⟨f y, hy⟩ d
  let iU := chart ρ f hf (Fin n) ⟨U, hU⟩
  have hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec := chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
  let N := modelEquiv iU l hU hi M
  obtain ⟨P, hP⟩ := of_formal ρ f hf hU y hy hx (dc := dc) M σ N hformal
  have hp : Generic f ρ hf y K dc P := by
    intro j a w
    rw [hP]
    exact hpure j a w
  refine ⟨hb, P, hp, fun Q hQ => ?_, hW, ?_⟩
  · exact (generic_unique f ρ hf y P Q hp hQ (fun _ _ => P.ramified_ext J)).symm
  · intro R _ _ W
    obtain ⟨S, he, hq, _⟩ := hS R W
    refine ⟨S, fun j => ?_, fun q j => ?_⟩
    · rw [hP]
      exact he j
    · rw [hP]
      exact hq q j


include hx in
set_option maxHeartbeats 1600000 in
theorem identify_ordinary (H : OrdinaryOn (n := n) π f ρ hf y d dc)
    (J : Ordinary ρ f hf (Fin n) y π d dc) :
    letI := LocallyOfFiniteType.isLocallyNoetherian π
    letI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
    letI := quotient_integral ρ f hf (Fin n)
    letI := toBase_surjective ρ f hf (Fin n)
    letI := (genericPull l).toAlgebra
    letI := (expansion d).toAlgebra
    (expansion dc).comp (genericPull f) = algebraMap X.functionField L ∧
    ∃ P : Presentation ρ f hf (Fin n) y dc L EL,
      Generic f ρ hf y L dc P ∧
      (∀ Q, Generic f ρ hf y L dc Q → Q = P) ∧
      Function.Bijective (AlgHom.pi P.σ : EL →ₐ[L] (Fin n → L)) ∧
      letI : CommRing EL := inferInstance
      letI : Algebra L EL := inferInstance
      ∀ (R : Type) [CommRing R] [Algebra L R], Function.Bijective
        (fun (a : (EL ⊗[L] R)ˣ) (j : Fin n) =>
          Units.map (splitProjection P.σ R j).toRingHom.toMonoidHom a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := nonempty_preimage f U
  have := quotient_integral ρ f hf (Fin n)
  have := toBase_surjective ρ f hf (Fin n)
  have := toBase_finite ρ f hf (Fin n)
  let _ := (genericPull l).toAlgebra
  let _ := (expansion d).toAlgebra
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  let _ := deckAction ρ (stable_preimage ρ f hf U)
  have := deck_scalar ρ f hf U
  let D := invariant G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) (Fin n)
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hm', hb, M, σ, _, hpure, hformal, hbij, _, hpoints⟩ :=
    ordinary π f ρ hf y hU hy H
  let _ := splitScalars p ((sectionToStalk hU ⟨f y, hy⟩).trans d)
  have := split_tower hU ⟨f y, hy⟩ d
  let iU := chart ρ f hf (Fin n) ⟨U, hU⟩
  have hi : iU ≫ l = CurveSpec.base Γ(X, U) D ≫ hU.fromSpec := chart_toBase ρ f hf (Fin n) ⟨U, hU⟩
  let N := modelEquiv iU l hU hi M
  obtain ⟨P, hP⟩ := of_formal ρ f hf hU y hy hx (dc := dc) M σ N hformal
  have hp : Generic f ρ hf y L dc P := by
    intro j a w
    rw [hP]
    exact hpure j a w
  refine ⟨hb, P, hp, fun Q hQ => ?_, ?_⟩
  · exact (generic_unique f ρ hf y P Q hp hQ (fun _ _ => P.ordinary_ext J)).symm
  · rw [funext hP]
    exact ⟨split_algebra N _ hbij, hpoints⟩


end Liu1912.CurveGlobal
