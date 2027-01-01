module

public import CurveQuotientChart

/-! Source of Step 2, over the original closed point and with one fixed
choice of the upper chart for every label. No root table is required
to identify the three possible pairs of local maps. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient
open AlgebraicGeometry CategoryTheory Limits Scheme.AffineZariskiSite CurveScheme Fibre.Affine
open CurveFibre Quadratic
open scoped Pointwise

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite G] [Finite I]

variable (y : Y) (π : X ⟶ Spec (.of ℂ)) (d : completedAt (f y) ≃+* O)
  (dc : completedAt y ≃+* O)

section
variable [IsAffineHom f]

structure Reflected (s : G) : Prop where
  onto : Function.Surjective (atLabel ρ f hf y (I := I))
  same : ∀ i j : I, atLabel ρ f hf y i = atLabel ρ f hf y j ↔ i = j ∨ i = s • j
  fixed : ∀ j : I, s • j = j → TwoMaps ρ f hf y j π d dc (RingHom.id O) discBaseChange
  moved : ∀ j : I, s • j ≠ j → TwoMaps ρ f hf y j π d dc discBaseChange (RingHom.id O)
  conjugate : ∀ (j : I) (a : Functions (toBase ρ f hf I) (f y)),
    dc (read ρ f hf y (s • j) a) = discTwist (dc (read ρ f hf y j a))

structure Ordinary : Prop where
  bijective : Function.Bijective (atLabel ρ f hf y (I := I))
  maps : ∀ j : I, TwoMaps ρ f hf y j π d dc (RingHom.id O) (RingHom.id O)


end

variable {d dc}
  [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
  [Smooth π] [Smooth (f ≫ π)] [MulAction.IsPretransitive G I]
  (hdim : topologicalKrullDim X = 1) (he : EtaleOrbit f ρ) (hx : IsClosed {f y})
  {t : completedAt (f y)}

include hdim he hx in
theorem reflected (s : G) (h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s)
    (C : BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc) :
    Reflected ρ f hf I y π d dc s := by
  refine ⟨onto_points ρ f hf y π hdim he, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [atLabel_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rcases (h g).mp hg with rfl | rfl
      · exact .inl (one_smul G _)
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, (h 1).mpr (.inl rfl), one_smul G _⟩
      · exact ⟨s, (h s).mpr (.inr rfl), rfl⟩
  · intro j hj
    exact fixed_chart ρ f hf y j π C hj (projection_at ρ f hf y hx π hdim he j).1
  · intro j hj
    obtain ⟨hi, hu⟩ := projection_at ρ f hf y hx π hdim he j
    refine free_chart ρ f hf y j π C.above discBaseChange C.pull ⟨hi, hu ?_⟩
    exact fun g hg hgj => ((h g).mp hg).resolve_right fun e => hj (e ▸ hgj)
  · intro j a
    have eq := (C.inertia _).symm.trans
      (congrArg dc (read_inertia ρ f hf y s ((h s).mpr (.inr rfl)) j a))
    rw [← eq, discTwist_twice]

include hdim he hx in
theorem ordinary (h : ∀ g, (ρ g).asIso.hom y = y → g = 1)
    (C : OrdinaryChart π f y t d dc) :
    Ordinary ρ f hf I y π d dc := by
  refine ⟨⟨?_, onto_points ρ f hf y π hdim he⟩, fun j => ?_⟩
  · intro i j hij
    obtain ⟨g, hg, rfl⟩ := (atLabel_eq ρ f hf y i j).mp hij
    rw [h g hg, one_smul]
  · obtain ⟨hi, hu⟩ := projection_at ρ f hf y hx π hdim he j
    exact free_chart ρ f hf y j π C.above (RingHom.id O) C.pull
      ⟨hi, hu (fun g hg _ => h g hg)⟩


end Liu1912.CurveQuotient
