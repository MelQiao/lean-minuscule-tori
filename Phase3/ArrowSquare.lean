module

public import ArrowInduced

/-! Acceptance criterion common to both branches. First descend
the actual map. Then prove the square on all divisors and compute
the kernel by transporting the model's relation image. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal CurveFibre
open Target CurveWeilBase WithConv Coalgebra Quadratic
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F E S A : Type} [Field F] [CommRing E] [Algebra F E]
  [CommRing S] [Algebra F S] [CommRing A] [HopfAlgebra F A] [IsCocomm F A]
  (W : Model F S E) (μ : A →ₐ[F] S)
variable {G V : Type} [CommRing G] [HopfAlgebra F G] [AddCommGroup V] [Module F V]
  (C : Centralizer F G A V) {D : Type} [Field D] [Algebra F D]
  {Ω : Type} [Field Ω] [Algebra D Ω] (B : ValuationSubring Ω)
variable {X Z : Scheme.{0}} {l : Z ⟶ X} {x : X} [Finite (CurveFibre.Points l x)]
  (P : D ⊗[F] E ≃+* Meromorphic l x)
  (w : ∀ z : CurveFibre.Points l x, completedAt z.val ≃+* O)
local notation "Div" => Words (CurveFibre.Points l x)
local notation "dof" => fun q : S →ₐ[F] D => valuation P w (weilUnit W q)

variable {D' Q' : Type} [AddGroup D'] [AddGroup Q']
  (iD : Words (CurveFibre.Points l x) ≃+ D') (iQ : C.Q D B ≃+ Q') (model : D' →+ Q')
  (relations : AddSubgroup (Words (CurveFibre.Points l x)))

/-- The geometric map is specified independently of iD, iQ and model.
The comparison and exactness apply to every map with this specification. -/
def Compared : Prop :=
  UnitsIntoNeutral W μ C B P ∧
  Function.Surjective (fun q : S →ₐ[F] D => image μ C q) ∧
  Function.Surjective (dof) ∧
  (∃! ψ, Induced W μ C B P w ψ) ∧
  ∀ ψ, Induced W μ C B P w ψ →
    (∀ d, iQ (ψ d) = model (iD d)) ∧ Function.Surjective ψ ∧ ψ.ker = relations

theorem compare (law : GroupLaw W μ)
    (units : UnitsIntoNeutral W μ C B P)
    (onto : Function.Surjective (fun q : S →ₐ[F] D => image μ C q))
    (comm : ∀ q : S →ₐ[F] D,
      iQ (C.classOf D B (image μ C q)) = model (iD (valuation P w (weilUnit W q))))
    (ker : ∀ d, iD d ∈ model.ker ↔ d ∈ relations) :
    Compared W μ C B P w iD iQ model relations := by
  refine ⟨units, onto, representatives W P w, unique_descent W μ C B P w law units, ?_⟩
  intro ψ hψ
  have eq (d) : iQ (ψ d) = model (iD d) := by
    obtain ⟨q, rfl⟩ := representatives W P w d
    rw [hψ q, comm q]
  refine ⟨eq, onto_divisors W μ C B P w hψ onto, SetLike.ext fun d => ?_⟩
  rw [← ker, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← eq,
    map_eq_zero_iff iQ iQ.injective]

theorem kernel_transport {Y Y' R : Type} [AddGroup Y] [AddGroup Y'] [AddGroup R]
    (i : Y ≃+ Y') (g : Y' →+ Q') (N : AddSubgroup R)
    (δ : R →+ Y) (δ' : R →+ Y') (step : ∀ m, i (δ m) = δ' m)
    (ker : g.ker = N.map δ') (d : Y) :
    i d ∈ g.ker ↔ d ∈ N.map δ := by
  rw [ker]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, i.injective ((step m).trans h)⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, (step m).symm⟩

end Liu1912.Arrow
