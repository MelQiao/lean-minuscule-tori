module

public import CurveDirectCover
public import CurveRootComparison
public import CurveStalkLabels

/-! At the same pair of points on a single geometric cover, relabel
both the Cartan root and the actual quotient pullbacks by the same g. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveScheme.FixedBase IsLocalRing
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
variable {X Y V : Scheme.{0}} {G : Type} [Group G] [Finite G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
    (hdim : topologicalKrullDim X = 1) {U : X.Opens}
    (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p]
    (τ : G →* Aut V)
    (A : Atlas (p ≫ U.ι) τ U d α)
    {Z : Scheme.{0}} {Δ : Type} [Group Δ] {δ : G →* Δ}
    {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (E : Auxiliary (p ≫ U.ι) τ δ d₀ σ)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)]

theorem DirectCover.compare
    (H : DirectCover π p τ A E S T hdim)
    (ha : ∀ g : G, ∀ a, α (g • a) = g • α a) :
    letI := (regular_noetherian π hdim p).1
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (i : V ⟶ Y) (ρ : G →* Aut Y)
      (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (sq : i ≫ f = p ≫ U.ι)
      (_ : IsOpenImmersion i) (_ : AlgebraicGeometry.IsFinite f)
      (_ : AlgebraicGeometry.Surjective f) (_ : AlgebraicGeometry.IsIntegral Y),
      ∀ (x : X) (hx : IsClosed {x}), (∃ y, f y = x) ∧
      ∀ (y : Y) (hy : f y = x),
      (x ∈ U → ∀ j : Fin n, Indices ρ f hf y j 1 1) ∧
      (x ∉ U → ∃ (v : P →+* Y.presheaf.stalk y) (a : R), Reads i f sq (A.frame x hx) v ∧
        S.s a ≠ 1 ∧ ExactInertia ρ y (S.s a) ∧
        Ideal.span {v (α a)} = maximalIdeal (Y.presheaf.stalk y) ∧
        (maximalIdeal (X.presheaf.stalk x)).map (pointPull f hy) =
          maximalIdeal (Y.presheaf.stalk y) ^ 2 ∧
        (∀ j : Fin n, (S.s a • j = j → Indices ρ f hf y j 1 2) ∧
          (S.s a • j ≠ j → Indices ρ f hf y j 2 1)) ∧
        ∀ (z : Y) (hz : f z = x), (∃ g, (ρ g).asIso.hom y = z) ∧
        ∃! w : P →+* Y.presheaf.stalk z, Reads i f sq (A.frame x hx) w ∧
          ∀ (g : G) (hg : (ρ g).asIso.hom y = z),
          ExactInertia ρ z (g * S.s a * g⁻¹) ∧
          pointPull (ρ g).asIso.hom hg (w (α (g • a))) = v (α a) ∧
          Ideal.span {w (α (g • a))} = maximalIdeal (Y.presheaf.stalk z) ∧
          (∀ (j : Fin n) l, completedPull (ρ g).asIso.hom hg (pullAt ρ f hf z hz (g • j) l) =
            pullAt ρ f hf y hy j l) ∧
          ∀ (t t' : completedAt x), Irreducible t → Irreducible t' →
            (∃ u, completedPull f hy t = u ^ 2) ∧
            (∃ u', completedPull f hz t' = u' ^ 2) ∧
            ∀ u u', completedPull f hy t = u ^ 2 → completedPull f hz t' = u' ^ 2 →
              ∃! b, IsUnit b ∧ algebraMap _ (completedAt y) (v (α a)) = u * completedPull f hy b ∧
              ∃! c, ChangeUnit f hy (ρ g).asIso.hom hg u u' c ∧ t' = t * c ^ 2 ∧
              ∃! b', IsUnit b' ∧
                algebraMap _ (completedAt z) (w (α (g • a))) = u' * completedPull f hz b' ∧
                b = c * b') := by
  have := (regular_noetherian π hdim p).1
  obtain ⟨_, Y, f, i, ρ, hf, sq, oi, fi, su, yi, _, sm, _, _, _, _, _, _, ei, _, reg,
    _, _, _, _, fq, _, _, _, _, _, _, _, points⟩ := H
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian (toBase ρ f hf (Fin n) ≫ π)
  refine ⟨Y, f, i, ρ, hf, sq, oi, fi, su, yi, ?_⟩
  intro x hx
  obtain ⟨ys, ⟨t, ht⟩, _, all, branch⟩ := points x hx
  obtain ⟨d₁, ⟨_, _, charts⟩, _⟩ := (all t ht).1
  refine ⟨ys, ?_⟩
  intro y hy
  constructor
  · intro hU
    obtain ⟨_, _, dc, ⟨_, _, _, _, _, _, J, _⟩, _⟩ := (charts y hy).1 hU
    exact J.stalks
  intro hU
  have H₀ := (branch hU).1
  obtain ⟨v, ⟨rv, a, hn, e, ir, tr⟩, _⟩ :=
    (H₀ y hy).1.compare_roots π hdim hf reg ei ha hx hy
  obtain ⟨_, _, dc, pull⟩ := (H₀ y hy).1.square_chart π hdim hf reg hx hy t ht
  refine ⟨v, a, rv, hn, e, (stalk_parameter_iff dc _).mpr ir,
    point_index f hy Quadratic.discBaseChange_X pull, ?_, ?_⟩
  · obtain ⟨s, ⟨hs, _, es, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, J, _⟩, _⟩ :=
      (charts y hy).2 hU
    have eq : s = S.s a := ((e _).mp ((es _).mpr (.inr rfl))).resolve_left hs
    subst s
    exact J.stalks
  intro z hz
  refine ⟨same_fibre ρ f hf π hdim reg.affine_orbit z y (hy.trans hz.symm), ?_⟩
  obtain ⟨w, ⟨rw', moves⟩, _⟩ := tr z hz (H₀ z hz).1
  refine ⟨w, ⟨rw', ?_⟩, fun _ h => h.1.unique rw'⟩
  intro g hg
  obtain ⟨ez, ro, irz, cc⟩ := moves g hg
  obtain ⟨_, _, dz, _⟩ := (H₀ z hz).1.square_chart π hdim hf reg hx hz t ht
  exact ⟨ez, ro, (stalk_parameter_iff dz _).mpr irz, pullAt_move ρ f hf y hy g z hg hz, cc⟩

end Liu1912.Cartan
