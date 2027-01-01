module

public import CurveWeilChange
public import CurveWeilSpecialization

/-! Specializations of transport to the two local fields. Both
presentations must agree with their actual generic maps. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [IsLocallyNoetherian X] {f : Y ⟶ X} [AlgebraicGeometry.IsFinite f]
  {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {n : ℕ} [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
  {y z : Y} {v : completedAt y ≃+* O} {w : completedAt z ≃+* O}
  [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]
  {x : X} (hy : f y = x) (hz : f z = x)
  (g : G) (hg : (ρ g).asIso.hom y = z)
  (d e : completedAt x ≃+* O)
  {R : Type} [CommRing R] [Algebra X.functionField R]
  {π : X ⟶ Spec (.of ℂ)} {s : G}
local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)

theorem transport_ramified
    (hv : ∀ a, v (completedPull f hy a) = discBaseChange (d a))
    (hw : ∀ a, w (completedPull f hz a) = discBaseChange (e a))
    (J : Reflected ρ f hf (Fin n) z π (hz.symm ▸ e) w s) :
    letI := (genericPull l).toAlgebra
    let U := discLift (changeAbove (ρ g).asIso hg v w)
    letI := (evenField.toRingHom.comp (expansion d)).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y v K (K ⊗[F₀] E₀)),
    Generic f ρ hf y K v P →
    ∀ (W : CurveWeilBase.Model F₀ R E₀) (q : R →ₐ[F₀] K),
      let a := Algebra.TensorProduct.comm F₀ E₀ K (CurveWeilBase.push F₀ q W.universal).val
      let u := rebase l hy (P.e a)
      let p := fun j => P.σ j a
      letI := (evenField.toRingHom.comp (expansion e)).toAlgebra
      ∀ (Q : Presentation ρ f hf (Fin n) z w K (K ⊗[F₀] E₀)),
      Generic f ρ hf z K w Q →
      ∃! q' : R →ₐ[F₀] K,
        (∀ r, algebraMap K L (q' r) = U (algebraMap K L (q r))) ∧
        let b := Algebra.TensorProduct.comm F₀ E₀ K (CurveWeilBase.push F₀ q' W.universal).val
        (∀ j, Q.σ (g • j) b = U (p j)) ∧ u = rebase l hz (Q.e b) := by
  let _ := (genericPull l).toAlgebra
  intro U
  let _ := (evenField.toRingHom.comp (expansion d)).toAlgebra
  intro P hP W q a u p
  let _ := (evenField.toRingHom.comp (expansion e)).toAlgebra
  intro Q hQ
  exact equivalent_point hy hz g hg d e discBaseChange hv hw evenField (fun t => (coe_discBaseChange t).symm) P hP W q Q hQ
    (fun h => Q.ramified_ext J h)


theorem transport_ordinary
    (hv : ∀ a, v (completedPull f hy a) = (RingHom.id O) (d a))
    (hw : ∀ a, w (completedPull f hz a) = (RingHom.id O) (e a))
    (J : Ordinary ρ f hf (Fin n) z π (hz.symm ▸ e) w) :
    letI := (genericPull l).toAlgebra
    let U := discLift (changeAbove (ρ g).asIso hg v w)
    letI := (expansion d).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y v L (L ⊗[F₀] E₀)),
    Generic f ρ hf y L v P →
    ∀ (W : CurveWeilBase.Model F₀ R E₀) (q : R →ₐ[F₀] L),
      let a := Algebra.TensorProduct.comm F₀ E₀ L (CurveWeilBase.push F₀ q W.universal).val
      let u := rebase l hy (P.e a)
      let p := fun j => P.σ j a
      letI := (expansion e).toAlgebra
      ∀ (Q : Presentation ρ f hf (Fin n) z w L (L ⊗[F₀] E₀)),
      Generic f ρ hf z L w Q →
      ∃! q' : R →ₐ[F₀] L,
        (∀ r, algebraMap L L (q' r) = U (algebraMap L L (q r))) ∧
        let b := Algebra.TensorProduct.comm F₀ E₀ L (CurveWeilBase.push F₀ q' W.universal).val
        (∀ j, Q.σ (g • j) b = U (p j)) ∧ u = rebase l hz (Q.e b) := by
  let _ := (genericPull l).toAlgebra
  intro U
  let _ := ((RingEquiv.refl L).toRingHom.comp (expansion d)).toAlgebra
  intro P hP W q a u p
  let _ := ((RingEquiv.refl L).toRingHom.comp (expansion e)).toAlgebra
  intro Q hQ
  exact equivalent_point hy hz g hg d e (RingHom.id O) hv hw (RingEquiv.refl L) (fun _ => rfl) P hP W q Q hQ
    (fun h => Q.ordinary_ext J h)

end Liu1912.CurveGlobal

