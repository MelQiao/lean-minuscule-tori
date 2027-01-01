module

public import CurveJoint
public import CurveChosenPoint

/-! The base point, parameter, auxiliary point and reflection can all be
fixed first. The two projections of a single punctured-disc point then
agree with the same completed chart. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory Quadratic CurveSpec CurveScheme CurveGlobal

variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y]
    (π : X ⟶ Spec (.of ℂ)) {U : X.Opens} (p : V ⟶ U.toScheme)
    (i : V ⟶ Y) [IsOpenImmersion i]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f]
    (sq : i ≫ f = p ≫ U.ι)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    {G : Type} [Group G] [Finite G] [MulSemiringAction G P] (τ : G →* Aut V)
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (A : Atlas (p ≫ U.ι) τ U d α)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction G (Fin n)]
    {Z : Scheme.{0}} (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (ei : i ≫ aux = proj)

/-- The identity of base points is used in the actual pullback.
In particular t lives at x and may be chosen before y. -/
def SquareOver (x : X) (y : Y) (hy : f y = x) (hx : IsClosed {x}) (s : G) : Prop :=
  ∃ (a : V) (ha : i a = genericPoint Y) (c : R) (w : P →+* Y.presheaf.stalk y),
    S.s c = s ∧ s ≠ 1 ∧ ∀ t : completedAt x, Irreducible t →
    ∃! d₁ : completedAt x ≃+* O,
      ComplexDisc π x d₁ ∧ d₁ t = PowerSeries.X ∧
      ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ l, s • l = b.s l)
        (dc : completedAt y ≃+* O) (u : completedAt y)
        (j : CurveSpec.space L ⟶ V) (ξ : V.presheaf.stalk a →+* L),
        ComplexDisc (f ≫ π) y dc ∧ Irreducible u ∧ dc u = PowerSeries.X ∧
        completedPull f hy t = u ^ 2 ∧
        (∀ v, completedPull f hy t = v ^ 2 → v = u ∨ v = -u) ∧
        (∀ v, dc (completedPull f hy v) = discBaseChange (d₁ v)) ∧
        (∀ v, dc (completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) v) = discTwist (dc v)) ∧
        completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
        CurveQuotient.Reflected ρ f hf (Fin n) y π (hy.symm ▸ d₁) dc s ∧
        RamifiedOn π f ρ hf y b s (hy.symm ▸ d₁) dc hb ∧
        j ≫ i = puncturedDisc dc ∧ j ≫ proj = puncturedDisc dc ≫ aux ∧
        j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d₁ ∧
        j ≫ (τ s).asIso.hom = conjugation ≫ j ∧
        j = Spec.map (CommRingCat.ofHom ξ) ≫ V.fromSpecStalk a ∧
        (∀ k, ξ ((A.frame (f y) (hy.symm ▸ hx)).value _ (base_image i (𝟙 V) ha f (p ≫ U.ι)
          (sq.trans (Category.id_comp _).symm)) k) =
          (dc (algebraMap (Y.presheaf.stalk y) (completedAt y) (w k)) : L)) ∧
        let v := algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α c))
        ∃! b₁ : completedAt x, IsUnit b₁ ∧ v = u * completedPull f hy b₁ ∧
          ∀ b₂ : completedAt x, IsUnit b₂ ∧ v = (-u) * completedPull f hy b₂ ↔ b₂ = -b₁

include ei in
set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem square_over (x : X) (y : Y) (hy : f y = x) (hx : IsClosed {x}) (hu : x ∉ U)
    (exists_t : ∃ t : completedAt x, Irreducible t)
    (s : G) (hs : ExactInertia ρ y s) (h : AtBranch A i f sq S ρ y (hy.symm ▸ hx))
    (src : ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple) :
    SquareOver π p i f sq τ ρ hf A S T aux proj x y hy hx s := by
  subst x
  obtain ⟨a, ha, c, w, hn, h⟩ := joint_branch π p i f sq τ ρ hf A S T y hx hu h src
  have eq : S.s c = s := by
    obtain ⟨t, ht⟩ := exists_t
    obtain ⟨e, _⟩ := h t ht
    exact ((hs _).mp ((e _).mpr (.inr rfl))).resolve_left hn
  subst s
  refine ⟨a, ha, c, w, rfl, hn, fun t ht => ?_⟩
  obtain ⟨e, b, hb, d₁, dc, u, j, ξ, C, ram, hu, irr, sqr, uniq, ref, hj, hp, act, sign, hξ, exp, units⟩ :=
    h t ht
  refine ⟨d₁, ⟨C.base, C.parameter, e, b, hb, dc, u, j, ξ, C.above, irr, hu, ?_, ?_, ?_, C.inertia,
    sign, ref, ram, hj, ?_, hp, act, hξ, exp, ?_⟩, fun k hk => hk.1.unique C.base hk.2.1 C.parameter⟩
  · rw [completedPull_rfl, sqr]
  · rw [completedPull_rfl]
    exact uniq
  · rw [completedPull_rfl]
    exact C.pull
  · rw [← ei, ← Category.assoc, hj]
  · rw [completedPull_rfl]
    exact units

end Liu1912.Cartan
