module

public import CurveQuotientPoints
public import CurveSchemeChart

/-! Formula (19.11) for points of the glued quotient. We keep the fibre
fixed when changing the chosen point, on divisors and on formal functions. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

open FreeAbelianGroup
variable {x : X} (y : Y) (hy : f y = x)

def mark (hy : f y = x) (j : I) : Points (toBase ρ f hf I) x :=
  ⟨label ρ f hf j y, (label_over ρ f hf y j).trans hy⟩

def divisor (hy : f y = x) : Words I →+ Words (Points (toBase ρ f hf I) x) :=
  FreeAbelianGroup.map (mark ρ f hf y hy)

theorem mark_move (g : G) (hg : f ((ρ g).asIso.hom y) = x) (j : I) :
    mark ρ f hf ((ρ g).asIso.hom y) hg (g • j) = mark ρ f hf y hy j :=
  Subtype.ext (congrArg (fun l : Y ⟶ quotient ρ f hf I => l y) (label_deck ρ f hf g j))

theorem divisor_move (g : G) (hg : f ((ρ g).asIso.hom y) = x) (m : Words I) :
    divisor ρ f hf ((ρ g).asIso.hom y) hg (FreeAbelianGroup.map (g • ·) m) =
      divisor ρ f hf y hy m := by
  rw [divisor, ← map_comp_apply, show mark ρ f hf ((ρ g).asIso.hom y) hg ∘ (g • ·) =
    (mark ρ f hf y hy : I → _) from funext (mark_move ρ f hf y hy g hg)]
  rfl

open scoped Classical in
theorem divisor_coeff [Fintype I] (m : Words I) (z : Points (toBase ρ f hf I) x) :
    toFinsupp (divisor ρ f hf y hy m) z =
      ∑ j, (if mark ρ f hf y hy j = z then toFinsupp m j else 0) :=
  Fibre.map_coeff (mark ρ f hf y hy) m z

def pullAt (hy : f y = x) (j : I) (a : Functions (toBase ρ f hf I) x) : completedAt y :=
  completedPull (label ρ f hf j) (show label ρ f hf j y = (mark ρ f hf y hy j).val from rfl)
    (a (mark ρ f hf y hy j))

theorem pullAt_point (j : I) (z : Points (toBase ρ f hf I) x)
    (hz : label ρ f hf j y = z.val) (a : Functions (toBase ρ f hf I) x) :
    pullAt ρ f hf y hy j a = completedPull (label ρ f hf j) hz (a z) := by
  have e : mark ρ f hf y hy j = z := Subtype.ext hz
  subst z
  rfl

theorem pullAt_move (g : G) (z : Y) (hz : (ρ g).asIso.hom y = z) (hx : f z = x)
    (j : I) (a : Functions (toBase ρ f hf I) x) :
    completedPull (ρ g).asIso.hom hz (pullAt ρ f hf z hx (g • j) a) =
      pullAt ρ f hf y hy j a := by
  have e : label ρ f hf (g • j) z = (mark ρ f hf y hy j).val :=
    (congrArg (label ρ f hf (g • j)) hz.symm).trans
      (congrArg (fun l : Y ⟶ quotient ρ f hf I => l y) (label_deck ρ f hf g j))
  rw [pullAt_point ρ f hf z hx _ _ e]
  exact DFunLike.congr_fun (pull_comp (label ρ f hf (g • j)) (ρ g).asIso.hom _
    (label_deck ρ f hf g j) e hz (show label ρ f hf j y = (mark ρ f hf y hy j).val from rfl)) _

theorem read_inertia (s : G) (hs : (ρ s).asIso.hom y = y) (j : I)
    (a : Functions (toBase ρ f hf I) (f y)) :
    completedPull (ρ s).asIso.hom hs (read ρ f hf y (s • j) a) = read ρ f hf y j a :=
  pullAt_move ρ f hf y rfl s y hs rfl j a

end Liu1912.CurveQuotient

