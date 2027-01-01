module

public import CurvePrescribedMap

/-! Prescribing the function of p. 384 specifies a unique Weil point
in a given presentation. A divisor alone does not fix such a point. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
  {F E A : Type} [CommRing F] [CommRing E] [CommRing A] [Algebra F E] [Algebra F A] [Algebra F K]
  {n : ℕ} [MulAction G (Fin n)] {s : G}
  (H : Reflected ρ f hf (Fin n) y π d dc s)
  (P : Presentation ρ f hf (Fin n) y dc K (K ⊗[F] E))
  [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
  (W : CurveWeilBase.Model F A E)
local notation "l" => (toBase ρ f hf (Fin n))
local notation "b" q:max => (W.ramified.points (AlgHom.liftEquiv F K A K q))

include H in
theorem exact_prescribed_parameter (j : Fin n)
    (t : completedAt (atLabel ρ f hf y j).val) (ht : Irreducible t) :
    ∃ a : Functions l (f y), Test l (atLabel ρ f hf y j) a ∧ a (atLabel ρ f hf y j) = t ∧
      ∃! q : A →ₐ[F] K,
        P.e (b q).val = regular l (f y) a ∧
        (∀ i, P.σ i (b q).val = (dc (read ρ f hf y i a) : L)) ∧
        (s • j = j → (P.σ j (b q).val).order = 2) ∧
        (s • j ≠ j → (P.σ j (b q).val).order = 1 ∧ (P.σ (s • j) (b q).val).order = 1) ∧
        (∀ i, i ≠ j → i ≠ s • j → P.σ i (b q).val = 1) := by
  choose v _ using H.discs
  obtain ⟨a, ⟨ha, eat, q, ⟨hu, _, hread⟩, _⟩, _⟩ := prescribed_at W P v j t ht
  obtain ⟨fixed, moved, _, rest⟩ := H.test j ha
  rw [weilUnit_ramified] at hu hread
  refine ⟨a, ha, eat, q, ⟨hu, hread, ?_, ?_, ?_⟩, ?_⟩
  · intro e
    rw [hread]
    exact fixed e
  · intro e
    rw [hread, hread]
    exact moved e
  · intro i h h'
    rw [hread, rest i h h', map_one, map_one]
  · intro q' hq'
    apply (AlgHom.liftEquiv F K A K).injective
    apply W.ramified.points.injective
    exact Units.ext (P.e.injective (hq'.1.trans hu.symm))

variable [Algebra F L]

omit [Algebra F K] in
theorem exact_ordinary_parameter (J : Ordinary ρ f hf (Fin n) y π d dc)
    (Q : Presentation ρ f hf (Fin n) y dc L (L ⊗[F] E))
    (j : Fin n) (t : completedAt (atLabel ρ f hf y j).val) (ht : Irreducible t) :
    ∃ a : Functions l (f y), Test l (atLabel ρ f hf y j) a ∧ a (atLabel ρ f hf y j) = t ∧
      ∃! q : A →ₐ[F] L,
        Q.e (weilUnit W q).val = regular l (f y) a ∧
        (∀ i, Q.σ i (weilUnit W q).val = (dc (read ρ f hf y i a) : L)) ∧
        (Q.σ j (weilUnit W q).val).order = 1 ∧
        ∀ i, i ≠ j → Q.σ i (weilUnit W q).val = 1 := by
  choose v _ using J.discs
  obtain ⟨a, ⟨ha, eat, q, ⟨hu, _, hread⟩, _⟩, _⟩ := prescribed_at W Q v j t ht
  obtain ⟨order, rest⟩ := J.test j ha
  refine ⟨a, ha, eat, q, ⟨hu, hread, ?_, ?_⟩, ?_⟩
  · rw [hread, order]
  · intro i h
    rw [hread, rest i h, map_one, map_one]
  · intro q' hq'
    exact (weilUnit_bijective W).injective (Units.ext (Q.e.injective (hq'.1.trans hu.symm)))

end Liu1912.CurveGlobal

