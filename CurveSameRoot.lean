module

public import CurveSameModel

/-! The root germ, the punctured point and the Weil maps can all
be read in the same chart at a prescribed point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory Quadratic CurveSpec CurveScheme CurveGlobal
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π] {U : X.Opens} (p : V ⟶ U.toScheme)
    (i : V ⟶ Y) [IsOpenImmersion i]
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] [AlgebraicGeometry.IsFinite f]
    (sq : i ≫ f = p ≫ U.ι)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    {G : Type} [Group G] [Finite G] [MulSemiringAction G P] (τ : G →* Aut V)
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    {R : Type} [Fintype R] [MulAction G R] {α : R → P} {d : D}
    (A : Atlas (p ≫ U.ι) τ U d α)
    {r : ℕ} {simple : Fin r → G} (S : Roots R simple)
    {n : ℕ} [NeZero n] {m : ℤ} (T : Table n r m) [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
    {Z : Scheme.{0}} (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (ei : i ≫ aux = proj)

def SameRoot (x : X) (y : Y) (hy : f y = x) (hx : IsClosed {x}) (s : G) : Prop :=
  ∃ (a : V) (ha : i a = genericPoint Y) (c : R) (w : P →+* Y.presheaf.stalk y),
    S.s c = s ∧ s ≠ 1 ∧
    (∀ k, algebraMap (Y.presheaf.stalk y) Y.functionField (w k) =
      Cartan.read i (𝟙 V) ha f (sq.trans (Category.id_comp _).symm)
        (A.frame (f y) (hy.symm ▸ hx)) k) ∧
    Irreducible (algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α c))) ∧
    ∀ t : completedAt x, Irreducible t →
    ∃! d₁ : completedAt x ≃+* O,
      ComplexDisc π x d₁ ∧ d₁ t = PowerSeries.X ∧
      ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ l, s • l = b.s l)
        (dc : completedAt y ≃+* O) (u : completedAt y)
        (j : CurveSpec.space L ⟶ V) (ξ : V.presheaf.stalk a →+* L),
        ComplexDisc (f ≫ π) y dc ∧ Irreducible u ∧ dc u = PowerSeries.X ∧
        completedPull f hy t = u ^ 2 ∧
        u ≠ -u ∧ (∀ v, completedPull f hy t = v ^ 2 ↔ v = u ∨ v = -u) ∧
        (∀ v, dc (completedPull f hy v) = discBaseChange (d₁ v)) ∧
        (∀ v, dc (completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) v) = discTwist (dc v)) ∧
        completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
        (∃ J : CurveQuotient.Reflected ρ f hf (Fin n) y π (hy.symm ▸ d₁) dc s,
          FixedBase.RamifiedWeil π f ρ hf y b hb J) ∧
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
theorem same_root (x : X) (y : Y) (hy : f y = x) (hx : IsClosed {x}) (hu : x ∉ U)
    (s : G) (hs : ExactInertia ρ y s) (h : AtBranch A i f sq S ρ y (hy.symm ▸ hx))
    (src : ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple) :
    SameRoot π p i f sq τ ρ hf A S T aux proj x y hy hx s := by
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  subst x
  obtain ⟨a, ha, _, c, hn, hs', w, ⟨hg, _, _, hirr, _, _, _, all⟩, _⟩ := h
  have eq : S.s c = s := ((hs _).mp ((hs' _).mpr (.inr rfl))).resolve_left hn
  subst s
  refine ⟨a, ha, c, w, rfl, hn, hg, hirr, fun t ht => ?_⟩
  obtain ⟨d₁, ⟨_, _, _, branch⟩, _⟩ := src t ht
  obtain ⟨s, ⟨_, e, b, hb, dc, u, C, irr, hu', sqr, sign, uniq, J, ram, _, j,
    ⟨hj, hp, act, _⟩, _⟩, _⟩ := branch hu
  have es : S.s c = s := ((e _).mp ((hs _).mpr (.inr rfl))).resolve_left hn
  subst s
  obtain ⟨ξ, hξ, exp⟩ := same_point i ha dc j hj f (sq.trans (Category.id_comp _).symm)
    (A.frame (f y) hx) w hg
  rw [completedPull_rfl]
  refine ⟨d₁, ⟨C.base, C.parameter, e, b, hb, dc, u, j, ξ, C.above, irr, hu', sqr,
    FixedBase.distinct_signs dc hu', fun v => ⟨uniq v, ?_⟩, C.pull, C.inertia, sign,
    ⟨J, weil_at_ramified π f ρ hf y hx ram J⟩, ram, hj, ?_, hp, act, hξ, exp, ?_⟩,
    fun k hk => hk.1.unique C.base hk.2.1 C.parameter⟩
  · rintro (rfl | rfl)
    · exact sqr
    · rw [neg_sq, sqr]
  · rw [← ei, ← Category.assoc, hj]
  · obtain ⟨_, _, _, _, roots⟩ := all t ht
    obtain ⟨b₁, ⟨hu₁, h₁⟩, unique⟩ := (roots u sqr).2
    have neg := (roots (-u) (by rw [neg_sq, sqr])).2
    refine ⟨b₁, ⟨hu₁, h₁, ?_⟩, fun q hq => unique q ⟨hq.1, hq.2.1⟩⟩
    have h₂ : IsUnit (-b₁) ∧ algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α c)) =
        -u * stalkPull f y (-b₁) := ⟨hu₁.neg, by rw [map_neg, neg_mul_neg]; exact h₁⟩
    exact fun b₂ => ⟨fun h' => neg.unique h' h₂, fun eq => eq.symm ▸ h₂⟩

end Liu1912.Cartan
