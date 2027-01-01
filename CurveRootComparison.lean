module

public import CurveRootTransport

/-! A single root chosen at y works at every translate z.  Both square
coordinates can be chosen independently.  All ring maps and comparison
factors are obtained from the geometric hypotheses. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal Quadratic
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {i : V ⟶ Y} [IsOpenImmersion i] {f : Y ⟶ X} [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsFinite f]
    {sq : i ≫ f = q} {x : X} {y : Y} {ρ : G →* Aut Y}
    {U : X.Opens} {R : Type} [Fintype R] [MulAction G R] {α : R → P}
    {d₀ : D} {A : Atlas q τ U d₀ α} {r : ℕ} {simple : Fin r → G} {S : Roots R simple}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [Smooth (f ≫ π)]
    (hdim : topologicalKrullDim X = 1)
    (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (reg : RegularPart f ρ U)

include π hdim hf reg in
theorem AtBranch.square_chart (hx : IsClosed {x}) (hy : f y = x)
    (H : AtBranch A i f sq S ρ y (hy.symm ▸ hx)) (t : completedAt x) (ht : Irreducible t) :
    (∃ u, completedPull f hy t = u ^ 2) ∧
    ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O),
      ∀ r, dc (completedPull f hy r) = discBaseChange (d r) := by
  subst x
  obtain ⟨_, ⟨_, a, hn, e, _⟩, _⟩ := H.read_root hx rfl
  obtain ⟨d, _, _, _, br⟩ := geometric_parameters π f hdim ρ hf reg.affine_orbit y hx t ht
  obtain ⟨dc, u, C, _, _, hu, _⟩ := br (S.s a) hn e
  rw [completedPull_rfl]
  exact ⟨⟨u, hu⟩, d, dc, C.pull⟩

include π hdim hf reg in
theorem AtBranch.compare_roots
    (ei : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
    (ha : ∀ g : G, ∀ a, α (g • a) = g • α a)
    (hx : IsClosed {x}) (hy : f y = x)
    (H : AtBranch A i f sq S ρ y (hy.symm ▸ hx)) :
    ∃! v : P →+* Y.presheaf.stalk y, Reads i f sq (A.frame x hx) v ∧
      ∃ a : R, S.s a ≠ 1 ∧ ExactInertia ρ y (S.s a) ∧
        Irreducible (algebraMap _ (completedAt y) (v (α a))) ∧
        ∀ (z : Y) (hz : f z = x), AtBranch A i f sq S ρ z (hz.symm ▸ hx) →
        ∃! w : P →+* Y.presheaf.stalk z, Reads i f sq (A.frame x hx) w ∧
          ∀ (g : G) (hg : (ρ g).asIso.hom y = z),
          ExactInertia ρ z (g * S.s a * g⁻¹) ∧
          pointPull (ρ g).asIso.hom hg (w (α (g • a))) = v (α a) ∧
          Irreducible (algebraMap _ (completedAt z) (w (α (g • a)))) ∧
          ∀ (t t' : completedAt x), Irreducible t → Irreducible t' →
            (∃ u, completedPull f hy t = u ^ 2) ∧
            (∃ u', completedPull f hz t' = u' ^ 2) ∧
            ∀ u u', completedPull f hy t = u ^ 2 → completedPull f hz t' = u' ^ 2 →
              ∃! b, IsUnit b ∧ algebraMap _ (completedAt y) (v (α a)) = u * completedPull f hy b ∧
              ∃! c, ChangeUnit f hy (ρ g).asIso.hom hg u u' c ∧ t' = t * c ^ 2 ∧
              ∃! b', IsUnit b' ∧
                algebraMap _ (completedAt z) (w (α (g • a))) = u' * completedPull f hz b' ∧
                b = c * b' := by
  obtain ⟨v, ⟨rv, a, hn, e, irr, factors⟩, _⟩ := H.read_root hx hy
  refine ⟨v, ⟨rv, a, hn, e, irr, ?_⟩, fun _ h => h.1.unique rv⟩
  intro z hz H'
  obtain ⟨w, ⟨rw', _⟩, _⟩ := H'.read_root hx hz
  refine ⟨w, ⟨rw', ?_⟩, fun _ h => h.1.unique rw'⟩
  intro g hg
  refine ⟨hg ▸ e.move g, ?_, ?_, ?_⟩
  · rw [rv.move rw' (ei g) hg, ha, inv_smul_smul]
  · apply (MulEquiv.irreducible_iff (openPull (ρ g).asIso.hom hg)).mp
    exact (rv.move_root rw' (ei g) hg ha a).symm ▸ irr
  intro t t' ht ht'
  obtain ⟨roots, d, dc, pull⟩ := H.square_chart π hdim hf reg hx hy t ht
  refine ⟨roots, (H'.square_chart π hdim hf reg hx hz t' ht').1, ?_⟩
  intro u u' hu hu'
  obtain ⟨b, ⟨hb, eq⟩, uniq⟩ := factors t ht u hu
  obtain ⟨c, ⟨hc, ec, iff'⟩, _⟩ :=
    rv.rescale rw' (ei g) hg (hf g) hy hz ha a pull ht ht' hu hu' eq
  have hu₀ : u ≠ 0 := by
    intro he
    apply ht.ne_zero
    apply square_injective f hy pull
    rw [hu, he, zero_pow (by decide : 2 ≠ 0), map_zero]
  refine ⟨b, ⟨hb, eq, c, ⟨hc, ec, ?_⟩, fun _ h => ChangeUnit.unique pull hu₀ h.1 hc⟩,
    fun _ h => uniq _ ⟨h.1, h.2.1⟩⟩
  obtain ⟨k, hk⟩ := hc.1
  subst c
  have eb : b = k.val * ((k⁻¹).val * b) := by simp
  exact ⟨(k⁻¹).val * b, ⟨(k⁻¹).isUnit.mul hb, (iff' _).mpr eb, eb⟩,
    fun _ h => k.isUnit.mul_right_inj.mp (h.2.2.symm.trans eb)⟩

end Liu1912.Cartan
