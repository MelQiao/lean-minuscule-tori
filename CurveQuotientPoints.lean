module

public import CurveFibrePoints
public import CurveQuotientFinite

/-! Fibres of the global quotient as scheme points. The labels represent
the same point exactly on the diagonal orbits. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

theorem label_over (y : Y) (j : I) : toBase ρ f hf I (label ρ f hf j y) = f y :=
  congrArg (fun l : Y ⟶ X => l y) (label_toBase ρ f hf j)

def atLabel (y : Y) (j : I) : Points (toBase ρ f hf I) (f y) :=
  ⟨label ρ f hf j y, label_over ρ f hf y j⟩

def read (y : Y) (j : I) : Functions (toBase ρ f hf I) (f y) →+* completedAt y :=
  (completedPull (label ρ f hf j) (show label ρ f hf j y = (atLabel ρ f hf y j).val from rfl)).comp
    (Pi.evalRingHom _ (atLabel ρ f hf y j))

theorem read_at (y : Y) (j : I) (z : Points (toBase ρ f hf I) (f y))
    (hz : label ρ f hf j y = z.val) (a : Functions (toBase ρ f hf I) (f y)) :
    read ρ f hf y j a = completedPull (label ρ f hf j) hz (a z) := by
  have e : atLabel ρ f hf y j = z := Subtype.ext hz
  subst z
  rfl

theorem label_local (U : X.affineOpens) (y : f ⁻¹ᵁ U.1) (j : I) :
    label ρ f hf j y.val = chart ρ f hf I U (localLabel ρ f hf U.1 j y) :=
  congrArg (fun l : (f ⁻¹ᵁ U.1).toScheme ⟶ quotient ρ f hf I => l y) (ι_label ρ f hf U j)


theorem label_eq (y z : Y) (i j : I) :
    label ρ f hf i y = label ρ f hf j z ↔
      ∃ g : G, (ρ g).asIso.hom z = y ∧ g • j = i := by
  constructor
  · intro e
    have hz := (label_over ρ f hf z j).symm.trans
      ((congrArg (toBase ρ f hf I) e.symm).trans (label_over ρ f hf y i))
    obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
    have hz' : f z ∈ U := hz.symm ▸ hy
    have h := (label_local ρ f hf ⟨U, hU⟩ ⟨y, hy⟩ i).symm.trans
      (e.trans (label_local ρ f hf ⟨U, hU⟩ ⟨z, hz'⟩ j))
    exact (CurveSpec.chartSheet_eq hU ρ f hf I ⟨f y, hy⟩ ⟨y, rfl⟩ ⟨z, hz⟩ hy hz' i j).mp
      ((chart ρ f hf I ⟨U, hU⟩).isOpenEmbedding.injective h)
  · rintro ⟨g, rfl, rfl⟩
    exact congrArg (fun l : Y ⟶ quotient ρ f hf I => l z) (label_deck ρ f hf g j)

theorem atLabel_eq (y : Y) (i j : I) :
    atLabel ρ f hf y i = atLabel ρ f hf y j ↔
      ∃ g : G, (ρ g).asIso.hom y = y ∧ g • j = i :=
  Subtype.ext_iff.trans (label_eq ρ f hf y y i j)

theorem exists_label (z : quotient ρ f hf I) :
    ∃ (y : Y) (j : I), f y = toBase ρ f hf I z ∧ label ρ f hf j y = z := by
  let x := toBase ρ f hf I z
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  have hz : z ∈ toBase ρ f hf I ⁻¹ᵁ U := hx
  rw [toBase_preimage ρ f hf I ⟨U, hU⟩] at hz
  obtain ⟨w, hw⟩ := hz
  have e : (chart ρ f hf I ⟨U, hU⟩ ≫ toBase ρ f hf I) w = x := by
    rw [Scheme.Hom.comp_apply, hw]
  rw [chart_toBase] at e
  obtain ⟨y, j, hy, he⟩ := CurveSpec.exists_chartSheet hU ρ f hf I ⟨x, hx⟩ w e
  exact ⟨y.val, j, hy, (label_local ρ f hf ⟨U, hU⟩ y j).trans
    ((congrArg (chart ρ f hf I ⟨U, hU⟩) he.symm).trans hw)⟩


end Liu1912.CurveQuotient
