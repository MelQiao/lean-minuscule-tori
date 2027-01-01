module

public import CurveWeilAtPoint
public import CurveWeilOrdinary

/-! The function with a prescribed parameter at a specified point
and value one at all other points gives a unique Weil point. The
order on the quotient is one for every choice of local charts. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveGlobal
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveFibre Quadratic Curve
open scoped TensorProduct Pointwise
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
    {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
    {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O} {dc : completedAt y ≃+* O}
    {F E A D : Type} [CommRing F] [CommRing E] [CommRing A] [Algebra F E] [Algebra F A]
    [Field D] [Algebra F D]
    {n : ℕ} [MulAction G (Fin n)] {s : G}
    [Finite (Points (toBase ρ f hf (Fin n)) (f y))]
    (W : CurveWeilBase.Model F A E)

local notation "l" => (toBase ρ f hf (Fin n))

def weilUnit (q : A →ₐ[F] D) : (D ⊗[F] E)ˣ :=
  Units.mapEquiv (Algebra.TensorProduct.comm F E D).toMulEquiv (CurveWeilBase.push F q W.universal)

theorem weilUnit_bijective : Function.Bijective (weilUnit W (D := D)) :=
  (Units.mapEquiv (Algebra.TensorProduct.comm F E D).toMulEquiv).bijective.comp (W.represents D)

theorem weilUnit_ramified [Algebra F K] (q : A →ₐ[F] K) :
    weilUnit W q = W.ramified.points (AlgHom.liftEquiv F K A K q) := by
  rw [W.ramified_points, Equiv.symm_apply_apply]
  rfl

variable [Algebra D L] (P : Presentation ρ f hf (Fin n) y dc D (D ⊗[F] E))

def Prescribed (j : Fin n) (t : completedAt (atLabel ρ f hf y j).val) : Prop :=
  ∃! a : Functions l (f y), Test l (atLabel ρ f hf y j) a ∧ a (atLabel ρ f hf y j) = t ∧
    ∃! q : A →ₐ[F] D,
      P.e (weilUnit W q).val = regular l (f y) a ∧
      (∀ v : ∀ z : Points l (f y), completedAt z.val ≃+* O,
        valuation P.e v (weilUnit W q) = FreeAbelianGroup.of (atLabel ρ f hf y j)) ∧
      ∀ i, P.σ i (weilUnit W q).val = (dc (read ρ f hf y i a) : L)

theorem prescribed_at (v : ∀ z : Points l (f y), completedAt z.val ≃+* O) (j : Fin n)
    (t : completedAt (atLabel ρ f hf y j).val) (ht : Irreducible t) : Prescribed W P j t := by
  obtain ⟨a, ha, eat⟩ := CurveFibre.prescribe l (atLabel ρ f hf y j) t ht
  obtain ⟨u, hu, val, hread⟩ := P.realize v ha
  obtain ⟨q, rfl⟩ := (weilUnit_bijective W (D := D)).surjective u
  refine ⟨a, ⟨ha, eat, q, ⟨hu, fun v' => (valuation_independent P.e v' v _).trans val,
    hread⟩, fun q' hq' => (weilUnit_bijective W).injective
      (Units.ext (P.e.injective (hq'.1.trans hu.symm)))⟩, ?_⟩
  rintro a' ⟨ha', ht', _⟩
  funext z
  by_cases hz : z = atLabel ρ f hf y j
  · subst z
    exact ht'.trans eat.symm
  · rw [ha.elsewhere z hz, ha'.elsewhere z hz]

end Liu1912.CurveGlobal

