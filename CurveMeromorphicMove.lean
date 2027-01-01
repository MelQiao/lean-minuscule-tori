module

public import CurveChange

/-! Compare labels over the very same base point. The induced change
of Laurent chart acts simultaneously on all meromorphic germs. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveFibre
open AlgebraicGeometry CategoryTheory

variable {X Z : Scheme.{0}} (l : Z ⟶ X) {x x' : X}

def rebase (h : x = x') : Meromorphic l x ≃+* Meromorphic l x' := by
  subst x'
  exact RingEquiv.refl _

end Liu1912.CurveFibre

namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory CurveScheme CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} [IsAffineHom f] {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite I] {x : X} {y z : Y}
  {v : completedAt y ≃+* O} {w : completedAt z ≃+* O}
  {F E F' E' : Type} [Field F] [Algebra F L] [CommRing E] [Algebra F E]
  [Field F'] [Algebra F' L] [CommRing E'] [Algebra F' E']
  (P : Presentation ρ f hf I y v F E) (Q : Presentation ρ f hf I z w F' E')
  (hy : f y = x) (hz : f z = x) (g : G) (hg : (ρ g).asIso.hom y = z)

local notation "l" => (toBase ρ f hf I)

def Presentation.atBase (P : Presentation ρ f hf I y v F E) (hy : f y = x) (j : I) :
    Meromorphic l x →+* L :=
  (P.localRead j).comp (rebase l hy).symm.toRingHom

theorem Presentation.atBase_regular (j : I) (a : Functions l x) :
    P.atBase hy j (regular l x a) = (v (pullAt ρ f hf y hy j a) : L) := by
  subst x
  exact P.localRead_regular j a

theorem Presentation.move (j : I) (a : Meromorphic l x) :
    Q.atBase hz (g • j) a = discLift (changeAbove (ρ g).asIso hg v w) (P.atBase hy j a) := by
  have he : Q.atBase hz (g • j) =
      (discLift (changeAbove (ρ g).asIso hg v w)).toRingHom.comp (P.atBase hy j) := by
    apply regular_ext l x
    intro r
    rw [Q.atBase_regular, RingHom.comp_apply, P.atBase_regular]
    change _ = discLift (changeAbove (ρ g).asIso hg v w) (v (pullAt ρ f hf y hy j r) : L)
    rw [discLift_coe, ← pullAt_move ρ f hf y hy g z hg hz j r, changeAbove_pull]
  exact DFunLike.congr_fun he a

include hg in
theorem Presentation.move_order (j : I) (a : Meromorphic l x) :
    (Q.atBase hz (g • j) a).order = (P.atBase hy j a).order := by
  rw [P.move Q hy hz g hg, order_discLift]

include hg in
theorem Presentation.sign (d : completedAt x ≃+* O)
    (hv : ∀ a, v (completedPull f hy a) = discBaseChange (d a))
    (hw : ∀ a, w (completedPull f hz a) = discBaseChange (d a)) :
    (∀ (j : I) a, Q.atBase hz (g • j) a = P.atBase hy j a) ∨
    (∀ (j : I) a, Q.atBase hz (g • j) a = twist (P.atBase hy j a)) := by
  rcases changeAbove_ramified (ρ g).asIso hg v w f (hf g) hy hz d hv hw with h | h
  · left
    intro j a
    rw [P.move Q hy hz g hg, h]
    have e : (discLift (RingEquiv.refl O)).toRingHom = RingHom.id L :=
      IsFractionRing.ringHom_ext (A := O) (fun b => discLift_coe _ b)
    exact DFunLike.congr_fun e _
  · right
    intro j a
    rw [P.move Q hy hz g hg, h]
    have e : (discLift discTwist).toRingHom = twistEquiv.toRingHom :=
      IsFractionRing.ringHom_ext (A := O) (fun b => (discLift_coe _ b).trans (coe_discTwist _))
    exact DFunLike.congr_fun e _

include hg in
theorem Presentation.no_sign (d : completedAt x ≃+* O)
    (hv : ∀ a, v (completedPull f hy a) = d a)
    (hw : ∀ a, w (completedPull f hz a) = d a) (j : I) (a : Meromorphic l x) :
    Q.atBase hz (g • j) a = P.atBase hy j a := by
  rw [P.move Q hy hz g hg, changeAbove_ordinary (ρ g).asIso hg v w f (hf g) hy hz d hv hw]
  have e : (discLift (RingEquiv.refl O)).toRingHom = RingHom.id L :=
    IsFractionRing.ringHom_ext (A := O) (fun b => discLift_coe _ b)
  exact DFunLike.congr_fun e _

end Liu1912.CurveQuotient
