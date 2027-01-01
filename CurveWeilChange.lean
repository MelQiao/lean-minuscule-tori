module

public import CurveResult
public import CurveWeilBase
public import CurveGaloisLabels

/-! Transport of a point of the global Weil model between two charts
on the same fibre, even if the base parameter and the upper point both
change. Every label is transported by one Laurent ring equivalence. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic
open scoped Pointwise
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {x : X} {y z : Y}
  {v : completedAt y ≃+* O} {w : completedAt z ≃+* O}
  {F E F' E' : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]
  [Field F'] [Algebra F' L] [CommRing E'] [Algebra F' E']
  (P : Presentation ρ f hf I y v F E) (Q : Presentation ρ f hf I z w F' E')
  (hy : f y = x) (hz : f z = x) (g : G) (hg : (ρ g).asIso.hom y = z)

local notation "l" => (toBase ρ f hf I)

theorem same_germ (sep : ∀ {a b}, (∀ i, Q.σ i a = Q.σ i b) → a = b)
    (a : E) (b : E')
    (h : ∀ i, Q.σ (g • i) b =
      discLift (changeAbove (ρ g).asIso hg v w) (P.σ i a)) :
    rebase l hy (P.e a) = rebase l hz (Q.e b) := by
  apply (rebase l hz).symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply Q.e.symm.injective
  rw [RingEquiv.symm_apply_apply]
  apply sep
  intro i
  obtain ⟨j, rfl⟩ := MulAction.surjective g i
  have m := P.move Q hy hz g hg j (rebase l hy (P.e a))
  have n : P.atBase hy j (rebase l hy (P.e a)) = P.σ j a := by
    change P.localRead j ((rebase l hy).symm (rebase l hy (P.e a))) = _
    rw [RingEquiv.symm_apply_apply, P.localRead_apply]
  rw [n, ← h] at m
  exact m

end Liu1912.CurveQuotient

namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  {f : Y ⟶ X} [AlgebraicGeometry.IsFinite f]
  {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {n : ℕ} [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
  {y z : Y} {v : completedAt y ≃+* O} {w : completedAt z ≃+* O}
  [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral (quotient ρ f hf (Fin n))]
  [AlgebraicGeometry.Surjective (toBase ρ f hf (Fin n))]
local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)
variable {F F' R : Type} [Field F] [Field F'] [Algebra X.functionField F] [Algebra X.functionField F']
  [Algebra F L] [Algebra F' L] [CommRing R] [Algebra X.functionField R]
  (g : G) (hg : (ρ g).asIso.hom y = z)

theorem same_global_evaluation :
    letI := (genericPull l).toAlgebra
    let U := discLift (changeAbove (ρ g).asIso hg v w)
    ∀ (P : Presentation ρ f hf (Fin n) y v F (F ⊗[F₀] E₀))
      (Q : Presentation ρ f hf (Fin n) z w F' (F' ⊗[F₀] E₀)),
    Generic f ρ hf y F v P → Generic f ρ hf z F' w Q →
    ∀ (q : R →ₐ[F₀] F) (q' : R →ₐ[F₀] F'),
      (∀ a, algebraMap F' L (q' a) = U (algebraMap F L (q a))) →
      ∀ (j : Fin n) (b : E₀ ⊗[F₀] R),
        Q.σ (g • j) (Algebra.TensorProduct.comm F₀ E₀ F' (CurveWeilBase.change F₀ E₀ q' b)) =
          U (P.σ j (Algebra.TensorProduct.comm F₀ E₀ F (CurveWeilBase.change F₀ E₀ q b))) := by
  let _ := (genericPull l).toAlgebra
  intro U P Q hP hQ q q' eq j b
  have := label_surjective ρ f hf j
  have := label_surjective ρ f hf (g • j)
  have hu (a : completedAt z) :
      (v (completedPull (ρ g).asIso.hom hg a) : L) = U.symm.toRingHom (w a : L) := by
    apply U.injective
    change discLift (changeAbove (ρ g).asIso hg v w) (v _ : L) = U (U.symm (w a : L))
    rw [discLift_coe, changeAbove_pull, RingEquiv.apply_symm_apply]
  have he (a : E₀) : expansion w (genericPull (label ρ f hf (g • j)) a) =
      U (expansion v (genericPull (label ρ f hf j) a)) := by
    have e := expansion_pull (ρ g).asIso.hom hg w v U.symm.toRingHom hu
      (genericPull (label ρ f hf (g • j)) a)
    have eq' := DFunLike.congr_fun (generic_triangle _ _ _ (label_deck ρ f hf g j)) a
    rw [RingHom.comp_apply] at eq'
    rw [eq'] at e
    exact (U.symm_apply_eq.mp e.symm)
  induction b using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    rw [CurveWeilBase.change, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
      hP, hQ, map_mul, eq, he]

end Liu1912.CurveGlobal

namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
  {f : Y ⟶ X} {y z : Y} {x : X} (hy : f y = x) (hz : f z = x)
  {v : completedAt y ≃+* O} {w : completedAt z ≃+* O}
  (g : Y ≅ Y) (hg : g.hom y = z) (hf : g.hom ≫ f = f)
  (d e : completedAt x ≃+* O) (k : O →+* O)
  (hv : ∀ a, v (completedPull f hy a) = k (d a))
  (hw : ∀ a, w (completedPull f hz a) = k (e a))
  {F R : Type} [Field F] [Algebra F L] [CommRing R] [Algebra X.functionField R]
  (T : L ≃+* F) (hT : ∀ a : O, algebraMap F L (T (a : L)) = (k a : L))
include hf hv hw hT in
theorem change_parameter_point :
    letI := (T.toRingHom.comp (expansion d)).toAlgebra
    ∀ q : R →ₐ[X.functionField] F,
      letI := (T.toRingHom.comp (expansion e)).toAlgebra
      ∃! q' : R →ₐ[X.functionField] F,
        ∀ a, algebraMap F L (q' a) =
          discLift (changeAbove g hg v w) (algebraMap F L (q a)) := by
  let _ := (T.toRingHom.comp (expansion d)).toAlgebra
  intro q
  let U₀ := discLift (d.symm.trans e)
  let U₁ := discLift (changeAbove g hg v w)
  let α := (algebraMap F L).comp T.toRingHom
  have square : α.comp U₀.toRingHom = U₁.toRingHom.comp α := by
    apply IsFractionRing.ringHom_ext (A := O)
    intro a
    change algebraMap F L (T (discLift (d.symm.trans e) (a : L))) =
      discLift (changeAbove g hg v w) (algebraMap F L (T (a : L)))
    rw [discLift_coe, hT, hT, discLift_coe, changeAbove_base g hg v w f hf hy hz d e k hv hw]
  have hq (a : X.functionField) : q (algebraMap X.functionField R a) = T (expansion d a) := q.commutes a
  let p := T.toRingHom.comp (U₀.toRingHom.comp (T.symm.toRingHom.comp q.toRingHom))
  let _ := (T.toRingHom.comp (expansion e)).toAlgebra
  have he : ∀ a, p (algebraMap X.functionField R a) = algebraMap X.functionField F a := by
    intro a
    change T (U₀ (T.symm (q (algebraMap X.functionField R a)))) = T (expansion e a)
    rw [hq]
    rw [RingEquiv.symm_apply_apply, expansion_change d e a]
  let q' : R →ₐ[X.functionField] F := ⟨p, he⟩
  have h' (a : R) : algebraMap F L (q' a) = U₁ (algebraMap F L (q a)) := by
    have h := DFunLike.congr_fun square (T.symm (q a))
    change algebraMap F L (T (U₀ (T.symm (q a)))) = U₁ (algebraMap F L (T (T.symm (q a)))) at h
    rw [RingEquiv.apply_symm_apply] at h
    exact h
  exact ⟨q', h', fun q'' h'' => AlgHom.ext fun a =>
    (algebraMap F L).injective ((h'' a).trans (h' a).symm)⟩
end Liu1912.CurveGlobal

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
  (d e : completedAt x ≃+* O) (k : O →+* O)
  (hv : ∀ a, v (completedPull f hy a) = k (d a))
  (hw : ∀ a, w (completedPull f hz a) = k (e a))
  {F R : Type} [Field F] [Algebra F L] [CommRing R] [Algebra X.functionField R]
  (T : L ≃+* F) (hT : ∀ a : O, algebraMap F L (T (a : L)) = (k a : L))
local notation "Z" => (quotient ρ f hf (Fin n))
local notation "l" => (toBase ρ f hf (Fin n))
local notation "F₀" => (Scheme.functionField X)
local notation "E₀" => (Scheme.functionField Z)
include hv hw hT in
theorem equivalent_point :
    letI := (genericPull l).toAlgebra
    let U := discLift (changeAbove (ρ g).asIso hg v w)
    letI := (T.toRingHom.comp (expansion d)).toAlgebra
    ∀ (P : Presentation ρ f hf (Fin n) y v F (F ⊗[F₀] E₀)),
    Generic f ρ hf y F v P →
    ∀ (W : CurveWeilBase.Model F₀ R E₀) (q : R →ₐ[F₀] F),
      let a := Algebra.TensorProduct.comm F₀ E₀ F (CurveWeilBase.push F₀ q W.universal).val
      let u := rebase l hy (P.e a)
      let p := fun j => P.σ j a
      letI := (T.toRingHom.comp (expansion e)).toAlgebra
      ∀ (Q : Presentation ρ f hf (Fin n) z w F (F ⊗[F₀] E₀)),
      Generic f ρ hf z F w Q →
      (∀ {a b}, (∀ i, Q.σ i a = Q.σ i b) → a = b) →
      ∃! q' : R →ₐ[F₀] F,
        (∀ r, algebraMap F L (q' r) = U (algebraMap F L (q r))) ∧
        let b := Algebra.TensorProduct.comm F₀ E₀ F (CurveWeilBase.push F₀ q' W.universal).val
        (∀ j, Q.σ (g • j) b = U (p j)) ∧ u = rebase l hz (Q.e b) := by
  let _ := (genericPull l).toAlgebra
  intro U
  let α := (T.toRingHom.comp (expansion d)).toAlgebra
  let _ := α
  intro P hP W q a u p
  let oldAlg : Algebra F (F ⊗[F₀] E₀) := inferInstance
  obtain ⟨q', eq, uniq⟩ := change_parameter_point hy hz (ρ g).asIso hg (hf g) d e k hv hw T hT q
  let β := (T.toRingHom.comp (expansion e)).toAlgebra
  let _ := β
  intro Q hQ sep
  let b := Algebra.TensorProduct.comm F₀ E₀ F (CurveWeilBase.push F₀ q' W.universal).val
  have h (j : Fin n) : Q.σ (g • j) b = U (p j) :=
    @same_global_evaluation X Y _ _ f _ G _ _ ρ hf n _ _ y z v w _ _ _ F F R _ _ α β _ _ _ _
      g hg P Q hP hQ q q' eq j W.universal.val
  refine ⟨q', ⟨eq, h, ?_⟩, fun q'' h => uniq q'' h.1⟩
  let _ := oldAlg
  exact same_germ P Q hy hz g hg sep a b h

end Liu1912.CurveGlobal
