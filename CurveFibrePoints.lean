module

public import CurveSpecCover
public import CurveStalkTransport
public import CurveTestFunction

/-! Formal functions on the support over a point, defined before any
coordinates. A chart covering that support identifies all completed
stalks at once. Pullbacks and the parameter test use actual stalks. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory CurveScheme CurveSpec Curve Fibre.Affine
open scoped Pointwise

variable {X Y Z : Scheme.{0}} (p : Z ⟶ X)

abbrev Points (x : X) := {z : Z // p z = x}

abbrev Functions (x : X) := ∀ z : Points p x, completedAt z.val

structure Test {x : X} (w : Points p x) (a : Functions p x) : Prop where
  parameter : Irreducible (a w)
  elsewhere : ∀ z, z ≠ w → a z = 1

theorem prescribe {x : X} (w : Points p x) (r : completedAt w.val) (hr : Irreducible r) :
    ∃ a : Functions p x, Test p w a ∧ a w = r := by
  classical
  let a := Function.update (fun z : Points p x => (1 : completedAt z.val)) w r
  have he : a w = r := Function.update_self _ _ _
  exact ⟨a, ⟨he.symm ▸ hr, fun _ h => Function.update_of_ne h _ _⟩, he⟩

variable {U : X.Opens} (hU : IsAffineOpen U) (x : U)
  {D : Type} [CommRing D] [Algebra Γ(X, U) D]
  (i : space D ⟶ Z) [IsOpenImmersion i]
  (hi : i ≫ p = base Γ(X, U) D ≫ hU.fromSpec)
  (hc : p ⁻¹ᵁ U = i.opensRange)

omit [IsOpenImmersion i] in
include hi in
theorem chart_over (q : (hU.primeIdealOf x).asIdeal.primesOver D) : p (i (point q.val)) = x.val := by
  rw [← Scheme.Hom.comp_apply, hi]
  exact (over_curve hU x D _).mpr (base_point (hU.primeIdealOf x).asIdeal q)

def toPoint (hi : i ≫ p = base Γ(X, U) D ≫ hU.fromSpec)
    (q : (hU.primeIdealOf x).asIdeal.primesOver D) : Points p x.val :=
  ⟨i (point q.val), chart_over p hU x i hi q⟩

include hc in
theorem points_bijective :
    Function.Bijective (toPoint p hU x i hi) := by
  constructor
  · intro q r e
    apply Subtype.ext
    exact congrArg PrimeSpectrum.asIdeal (i.isOpenEmbedding.injective
      (congrArg Subtype.val e))
  · rintro ⟨z, hz⟩
    have hm : z ∈ p ⁻¹ᵁ U := show p z ∈ U from hz.symm ▸ x.property
    rw [hc] at hm
    obtain ⟨t, rfl⟩ := hm
    rw [← Scheme.Hom.comp_apply, hi] at hz
    let z : Support (hU.primeIdealOf x).asIdeal D := ⟨t, (over_curve hU x D t).mp hz⟩
    exact ⟨(supportEquiv (hU.primeIdealOf x).asIdeal D).symm z, rfl⟩

def pointsEquiv (hi : i ≫ p = base Γ(X, U) D ≫ hU.fromSpec)
    (hc : p ⁻¹ᵁ U = i.opensRange) : (hU.primeIdealOf x).asIdeal.primesOver D ≃ Points p x.val :=
  Equiv.ofBijective _ (points_bijective p hU x i hi hc)

variable [(hU.primeIdealOf x).asIdeal.IsMaximal] [Algebra.IsIntegral Γ(X, U) D]

def discEquiv (hi : i ≫ p = base Γ(X, U) D ≫ hU.fromSpec) (q : (hU.primeIdealOf x).asIdeal.primesOver D) :
    completedAt (toPoint p hU x i hi q).val ≃+* discAt q :=
  (openPull i (show i (point q.val) = (toPoint p hU x i hi q).val from rfl)).trans
    (completedOver (hU.primeIdealOf x).asIdeal q).symm

def onChart (hi : i ≫ p = base Γ(X, U) D ≫ hU.fromSpec)
    (hc : p ⁻¹ᵁ U = i.opensRange) :
    Functions p x.val ≃+* (∀ q : (hU.primeIdealOf x).asIdeal.primesOver D, discAt q) :=
  (RingEquiv.piCongrLeft' (fun z : Points p x.val => completedAt z.val)
    (pointsEquiv p hU x i hi hc).symm).trans (RingEquiv.piCongrRight (discEquiv p hU x i hi))

theorem onChart_apply (a : Functions p x.val) (q : (hU.primeIdealOf x).asIdeal.primesOver D) :
    onChart p hU x i hi hc a q = discEquiv p hU x i hi q (a (toPoint p hU x i hi q)) := rfl

theorem onChart_pull (a : Functions p x.val) (q : (hU.primeIdealOf x).asIdeal.primesOver D) :
    completedOver (hU.primeIdealOf x).asIdeal q (onChart p hU x i hi hc a q) =
      completedPull i (show i (point q.val) = (toPoint p hU x i hi q).val from rfl)
        (a (toPoint p hU x i hi q)) := by
  rw [onChart_apply, discEquiv, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  rfl

theorem onChart_test (a : Functions p x.val) (q : (hU.primeIdealOf x).asIdeal.primesOver D) :
    Test p (toPoint p hU x i hi q) a ↔ TestFunction q (onChart p hU x i hi hc a) := by
  have he (z : (hU.primeIdealOf x).asIdeal.primesOver D) :
      onChart p hU x i hi hc a z = 1 ↔ a (toPoint p hU x i hi z) = 1 :=
    map_eq_one_iff _ (discEquiv p hU x i hi z).injective
  have eq : Irreducible (onChart p hU x i hi hc a q) ↔
      Irreducible (a (toPoint p hU x i hi q)) :=
    MulEquiv.irreducible_iff (discEquiv p hU x i hi q)
  have hb := points_bijective p hU x i hi hc
  constructor
  · intro h
    exact ⟨eq.mpr h.parameter, fun z hz => (he z).mpr
      (h.elsewhere _ (hb.1.ne hz))⟩
  · intro h
    refine ⟨eq.mp h.parameter, fun z hz => ?_⟩
    obtain ⟨r, rfl⟩ := hb.2 z
    exact (he r).mp (h.elsewhere _ (fun e => hz (congrArg _ e)))


/-- Both routes use the map of completed stalks of the given morphism.
The first route works in the affine chart, the other in the ambient schemes. -/
theorem pull_onChart (a : Functions p x.val) (q : (hU.primeIdealOf x).asIdeal.primesOver D)
    (σ : Y ⟶ Z) {V : Y.Opens} (m : V.toScheme ⟶ space D) (he : V.ι ≫ σ = m ≫ i)
    (y : V) (hm : m y = point q.val)
    (hs : σ y.val = (toPoint p hU x i hi q).val) :
    toAmbient y (completedPull m hm
      (completedOver (hU.primeIdealOf x).asIdeal q (onChart p hU x i hi hc a q))) =
      completedPull σ hs (a (toPoint p hU x i hi q)) := by
  have hl : (V.ι ≫ σ) y = (toPoint p hU x i hi q).val := hs
  have e := (pull_comp i m _ he.symm
      (show i (point q.val) = (toPoint p hU x i hi q).val from rfl) hm hl).trans
    (pull_comp σ V.ι _ rfl hs (show V.ι y = y.val from rfl) hl).symm
  rw [onChart_pull, ← RingHom.comp_apply, e, RingHom.comp_apply, toAmbient_pull]



theorem onChart_nonzero (a : Functions p x.val) :
    (∀ z, a z ≠ 0) ↔ ∀ q, onChart p hU x i hi hc a q ≠ 0 := by
  have eq (q : (hU.primeIdealOf x).asIdeal.primesOver D) :
      onChart p hU x i hi hc a q ≠ 0 ↔ a (toPoint p hU x i hi q) ≠ 0 :=
    map_ne_zero_iff _ (discEquiv p hU x i hi q).injective
  exact ⟨fun h q => (eq q).mpr (h _), fun h z => by
    obtain ⟨q, rfl⟩ := (points_bijective p hU x i hi hc).2 z
    exact (eq q).mp (h q)⟩


end Liu1912.CurveFibre
