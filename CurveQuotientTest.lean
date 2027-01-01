module

public import CurveQuotientLocal

/-! The test function on p. 384, now on the *global* quotient. Its
parameter may be prescribed arbitrarily. The orders are calculated on
the genuine pullbacks in one coordinate at the chosen point upstairs. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] {ρ : G →* Aut Y}
  {f : Y ⟶ X} {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
  {I : Type} [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

variable {y : Y} {π : X ⟶ Spec (.of ℂ)} {d : completedAt (f y) ≃+* O}
  {dc : completedAt y ≃+* O}

local notation "P" => (toBase ρ f hf I)

theorem read_eq (j : I) (a : Functions P (f y)) :
    read ρ f hf y j a = stalkPull (label ρ f hf j) y (a (atLabel ρ f hf y j)) := by
  exact DFunLike.congr_fun (completedPull_rfl (label ρ f hf j) (y := y)) _

theorem read_elsewhere (j i : I) {a : Functions P (f y)}
    (ha : Test P (atLabel ρ f hf y j) a)
    (h : atLabel ρ f hf y i ≠ atLabel ρ f hf y j) : read ρ f hf y i a = 1 := by
  rw [read_eq, ha.elsewhere _ h]
  exact map_one _

theorem TwoMaps.disc {j : I} {l r : O →+* O}
    (H : TwoMaps ρ f hf y j π d dc l r) :
    ∃ e : completedAt (atLabel ρ f hf y j).val ≃+* O,
      ComplexDisc (P ≫ π) (atLabel ρ f hf y j).val e := by
  obtain ⟨e, he, _⟩ := H
  exact ⟨e, he⟩

theorem test_at (w : Points P (f y)) (e : completedAt w.val ≃+* O) :
    ∃ a : Functions P (f y), Test P w a := by
  obtain ⟨a, ha, _⟩ := CurveFibre.prescribe P w (e.symm PowerSeries.X)
    (PowerSeries.irreducible_X.map e.symm)
  exact ⟨a, ha⟩

variable {s : G}

theorem Reflected.discs (H : Reflected ρ f hf I y π d dc s) (w : Points P (f y)) :
    ∃ e : completedAt w.val ≃+* O, ComplexDisc (P ≫ π) w.val e := by
  obtain ⟨j, rfl⟩ := H.onto w
  by_cases h : s • j = j
  · exact (H.fixed j h).disc
  · exact (H.moved j h).disc

theorem Ordinary.discs (H : Ordinary ρ f hf I y π d dc) (w : Points P (f y)) :
    ∃ e : completedAt w.val ≃+* O, ComplexDisc (P ≫ π) w.val e := by
  obtain ⟨j, rfl⟩ := H.bijective.2 w
  exact (H.maps j).disc


theorem Reflected.test (H : Reflected ρ f hf I y π d dc s) (j : I)
    {a : Functions P (f y)} (ha : Test P (atLabel ρ f hf y j) a) :
    (s • j = j → (dc (read ρ f hf y j a) : L).order = 2) ∧
    (s • j ≠ j → (dc (read ρ f hf y j a) : L).order = 1 ∧
      (dc (read ρ f hf y (s • j) a) : L).order = 1) ∧
    dc (read ρ f hf y (s • j) a) = discTwist (dc (read ρ f hf y j a)) ∧
    ∀ i : I, i ≠ j → i ≠ s • j → read ρ f hf y i a = 1 := by
  refine ⟨fun hj => ?_, fun hj => ?_, H.conjugate j a, fun i hij hi => ?_⟩
  · obtain ⟨e, _, _, up⟩ := H.fixed j hj
    have eq : dc (read ρ f hf y j a) = discBaseChange (e (a (atLabel ρ f hf y j))) :=
      (congrArg dc (read_eq j a)).trans (up _)
    rw [eq]
    exact (parameter_orders (ha.parameter.map e)).2.2
  · obtain ⟨e, _, _, up⟩ := H.moved j hj
    have eq : dc (read ρ f hf y j a) = e (a (atLabel ρ f hf y j)) :=
      (congrArg dc (read_eq j a)).trans (up _)
    rw [H.conjugate, eq]
    have hh := parameter_orders (ha.parameter.map e)
    exact ⟨hh.1, hh.2.1⟩
  · exact read_elsewhere j i ha fun he => ((H.same i j).mp he).elim hij hi

theorem Ordinary.test (H : Ordinary ρ f hf I y π d dc) (j : I)
    {a : Functions P (f y)} (ha : Test P (atLabel ρ f hf y j) a) :
    (dc (read ρ f hf y j a) : L).order = 1 ∧
      ∀ i : I, i ≠ j → read ρ f hf y i a = 1 := by
  obtain ⟨e, _, _, up⟩ := H.maps j
  have eq : dc (read ρ f hf y j a) = e (a (atLabel ρ f hf y j)) :=
    (congrArg dc (read_eq j a)).trans (up _)
  rw [eq]
  exact ⟨order_coe_parameter (ha.parameter.map e), fun i hi =>
    read_elsewhere j i ha (H.bijective.1.ne hi)⟩


end Liu1912.CurveQuotient
