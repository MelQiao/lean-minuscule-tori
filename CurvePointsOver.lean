module

public import CurveFromOpen
public import CurveOpenPoint

/-! Liu v3, pp. 371–372 and 384. Both punctured-disc morphisms to the
given regular cover have the same topological image. They are distinct
as scheme morphisms and are interchanged by the prescribed inertia. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Quadratic CurveSpec TopologicalSpace

section
variable {X V : Scheme.{0}} {G : Type} [Group G]
theorem finite_of_regular_orbit (π : X ⟶ Spec (.of ℂ)) [IsProper π] (U : X.Opens)
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [ConnectedSpace V]
    (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
    (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z) :
    Finite G := by
  have := LocallyOfFiniteType.jacobsonSpace (p ≫ U.ι ≫ π)
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (X := V) Set.univ_nonempty isOpen_univ.isLocallyClosed
  have hcy : IsClosed {p y} := by
    simpa only [Set.image_singleton] using p.isClosedMap _ (show IsClosed {y} from hy)
  let act (g : G) : p ⁻¹' {p y} := ⟨(τ g).asIso.hom y, by
    change p ((τ g).asIso.hom y) = p y
    rw [← Scheme.Hom.comp_apply, hτ]⟩
  have : Finite (p ⁻¹' {p y}) := (p.finite_preimage_singleton (p y)).to_subtype
  apply Finite.of_injective act
  intro g k e
  exact (tor y hcy (act k).val (act k).property).unique (congrArg Subtype.val e) rfl

end

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
  (σ : Y ⟶ Spec (.of ℂ)) [Smooth σ] [IsProper σ]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  (hdim : topologicalKrullDim X = 1) (U : X.Opens)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Etale p] [ConnectedSpace V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i)
  (hp : p ≫ U.ι ≫ π = i ≫ σ)
  (τ : G →* Aut V) (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)

include hdim hi hp hτ tor in
set_option maxHeartbeats 1600000 in
theorem open_points :
    ∃ (f : Y ⟶ X) (ρ : G →* Aut Y), i ≫ f = p ≫ U.ι ∧ f ≫ π = σ ∧
      (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) ∧ RegularPart f ρ U ∧
      ∀ (y : Y), IsClosed {f y} → ∀ (t : completedAt (f y)), Irreducible t →
      (f y ∈ U → ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
        OrdinaryChart π f y t d dc ∧ ∃! j : space O ⟶ V, j ≫ i = formalDisc dc ∧
          j ≫ p ≫ U.ι = formalDisc d ∧
          (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ ℂ)) ≫ j) ≫ i =
            puncturedDisc dc) ∧
      ∀ s : G, s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
        f y ∉ U ∧
        ∃ (d : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O),
          BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc ∧
          (∀ k : space O ⟶ V, k ≫ i ≠ formalDisc dc) ∧
          ∃ b : space K ⟶ U.toScheme, b ≫ U.ι = basePoint d ∧
            ∃! j : space L ⟶ V, j ≫ i = puncturedDisc dc ∧
              j ≫ p = CurveSpec.base K L ≫ b ∧
              j ≫ (τ s).asIso.hom = conjugation ≫ j ∧
              j ≫ (τ s).asIso.hom ≠ j ∧
              j ≫ p ≫ U.ι ≫ π =
                Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ ℂ).comp PowerSeries.C)) := by
  have := finite_of_regular_orbit π U p τ hτ tor
  obtain ⟨hdY, _⟩ := model_of_open σ π hdim U p i hi hp τ hτ tor
  obtain ⟨f, ρ, hc, hf, he, hi', reg, params⟩ :=
    parameters_from_open σ π hdim U p i hi hp τ hτ tor
  subst σ
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdY
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  obtain ⟨e, heo, _⟩ := identify_preimage f U p i hi hc
  refine ⟨f, ρ, hc, rfl, he, hi', reg, fun y hx t ht => ?_⟩
  obtain ⟨ord, br⟩ := (params (f y) hx).2.2 y rfl t ht
  constructor
  · intro hiU
    obtain ⟨d, dc, hd, hdc, hdt, _, _, hpull⟩ := ord hiU
    rw [completedPull_rfl] at hpull
    have C : OrdinaryChart π f y t d dc := ⟨hd, hdc, hdt, hpull⟩
    have hy : y ∈ Set.range i := by
      rw [← heo]
      obtain ⟨v, hv⟩ := e.hom.surjective ⟨y, hiU⟩
      exact ⟨v, by rw [Scheme.Hom.comp_apply, hv]; rfl⟩
    exact ⟨d, dc, C, C.open_point p i hc hy⟩
  · intro s hs h
    obtain ⟨hn, d, dc, _, hd, hdc, hdt, _, _, _, _, hpull, hact, _⟩ := br s hs h
    rw [completedPull_rfl] at hpull
    have C : BranchChart π f y t (ρ s).asIso.hom ((h s).mpr (.inr rfl)) d dc :=
      ⟨hd, hdc, hdt, hpull, hact⟩
    obtain ⟨neg, j, ⟨hj, hbase, hconj, hπ⟩, _⟩ :=
      C.open_point p i hc (τ s).asIso.hom (hi' s) hn
    have : Nonempty U.toScheme := ⟨p (Classical.arbitrary V)⟩
    obtain ⟨b', hb', _⟩ := puncturedDisc_lift d U.ι
    let b := Spec.map (CommRingCat.ofHom Curve.evenField.toRingHom) ≫ b'
    have hb : b ≫ U.ι = basePoint d := by unfold b; rw [Category.assoc, hb']; rfl
    refine ⟨hn, d, dc, C, neg, b, hb, j, ⟨hj, ?_, hconj, ?_, hπ⟩,
      fun j' hj' => (cancel_mono i).mp (hj'.1.trans hj.symm)⟩
    · rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hb, hbase]
    · intro hjfix
      have hd : IsDominant (puncturedDisc dc) := by
        constructor
        intro z
        have hsub : {genericPoint Y} ⊆ Set.range (puncturedDisc dc) :=
          Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint L, puncturedDisc_apply dc _⟩
        exact closure_mono hsub (show z ∈ closure {genericPoint Y} by rw [genericPoint_spec Y]; trivial)
      have hid : (ρ s).asIso.hom = 𝟙 Y := by
        apply ext_of_isDominant_of_isSeparated f ((he s).trans (Category.id_comp _).symm)
          (puncturedDisc dc)
        rw [← hj, Category.assoc, hi' s, ← Category.assoc, hjfix, Category.comp_id]
      have := LocallyOfFiniteType.jacobsonSpace π
      obtain ⟨z, hz⟩ := reg.connected.nonempty
      obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints (Z := (U : Set X))
        ⟨f z, hz⟩ U.isOpen.isLocallyClosed
      obtain ⟨w, rfl⟩ := f.surjective x
      apply hs
      apply (reg.orbit w hx hclosed w rfl).unique
      · rw [hid]; rfl
      · rw [map_one]; rfl

end Liu1912.CurveScheme

