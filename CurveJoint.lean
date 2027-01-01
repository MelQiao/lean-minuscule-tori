module

public import CurveAtlasSource
public import CurveGenericArrow

/-! One chart and the same punctured-disc point give all Cartan
expansions, the reflection on minuscule labels and the source comparison.
Both signs of the square root and their unique base units are recorded. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory Quadratic CurveSpec CurveScheme CurveGlobal

section
variable {X Y V : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian Y]
    (i : V ⟶ Y) [IsOpenImmersion i] {a : V} (ha : i a = genericPoint Y)
    {y : Y} (dc : completedAt y ≃+* O)
    (j : CurveSpec.space L ⟶ V) (hj : j ≫ i = puncturedDisc dc)
    {q : V ⟶ X} (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    (sq : i ≫ f = 𝟙 V ≫ q)
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P]
    {G : Type} [Group G] [MulSemiringAction G P] {τ : G →* Aut V}
    (F : Cartan.Frame q τ D P (f y))
    (w : P →+* Y.presheaf.stalk y)
    (hg : ∀ b, algebraMap (Y.presheaf.stalk y) Y.functionField (w b) = read i (𝟙 V) ha f sq F b)

include hj hg in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem same_point :
    ∃ ξ : V.presheaf.stalk a →+* L,
      j = Spec.map (CommRingCat.ofHom ξ) ≫ V.fromSpecStalk a ∧
      ∀ b, ξ (F.value _ (base_image i (𝟙 V) ha f q sq) b) =
        (dc (algebraMap (Y.presheaf.stalk y) (completedAt y) (w b)) : L) := by
  let ξ := (expansion dc).comp (componentField i ha).symm.toRingHom
  refine ⟨ξ, ?_, ?_⟩
  · rw [← cancel_mono i, hj, puncturedDisc_generic, Category.assoc, ← stalk_spec i ha,
      ← Spec.map_comp_assoc]
    have he : CommRingCat.ofHom (pointPull i ha) ≫ CommRingCat.ofHom ξ =
        CommRingCat.ofHom (expansion dc) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      exact congrArg (expansion dc) ((componentField i ha).symm_apply_apply z)
    rw [he]
  · intro b
    rw [← expansion_stalk, hg, Cartan.read, RingHom.comp_apply, Cartan.evaluation, RingHom.comp_apply,
      pointPull_self, Scheme.Hom.stalkMap_id]
    rfl
end

section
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
    (y : Y) (hx : IsClosed {f y})
    (hu : f y ∉ U) (h : AtBranch A i f sq S ρ y hx)
    (src : ∀ t : completedAt (f y), Irreducible t → SourceAt π p i τ hf y t T simple)

include h src hu in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
theorem joint_branch :
    ∃ (a : V) (ha : i a = genericPoint Y) (c : R) (w : P →+* Y.presheaf.stalk y),
      S.s c ≠ 1 ∧ ∀ t : completedAt (f y), Irreducible t →
      ∃ (e : ExactInertia ρ y (S.s c)) (b : Branch T) (hb : ∀ j, S.s c • j = b.s j)
        (d₁ : completedAt (f y) ≃+* O) (dc : completedAt y ≃+* O) (z : completedAt y)
        (j : CurveSpec.space L ⟶ V) (ξ : V.presheaf.stalk a →+* L),
        BranchChart π f y t (ρ (S.s c)).asIso.hom ((e _).mpr (.inr rfl)) d₁ dc ∧
        RamifiedOn π f ρ hf y b (S.s c) d₁ dc hb ∧ dc z = PowerSeries.X ∧
        Irreducible z ∧ stalkPull f y t = z ^ 2 ∧
        (∀ u : completedAt y, stalkPull f y t = u ^ 2 → u = z ∨ u = -z) ∧
        CurveQuotient.Reflected ρ f hf (Fin n) y π d₁ dc (S.s c) ∧
        j ≫ i = puncturedDisc dc ∧
        j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d₁ ∧
        j ≫ (τ (S.s c)).asIso.hom = conjugation ≫ j ∧
        completedPull (ρ (S.s c)).asIso.hom ((e _).mpr (.inr rfl)) z = -z ∧
        j = Spec.map (CommRingCat.ofHom ξ) ≫ V.fromSpecStalk a ∧
        (∀ k, ξ ((A.frame (f y) hx).value _ (base_image i (𝟙 V) ha f (p ≫ U.ι)
          (sq.trans (Category.id_comp _).symm)) k) =
          (dc (algebraMap (Y.presheaf.stalk y) (completedAt y) (w k)) : L)) ∧
        let v := algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α c))
        ∃! b₁ : completedAt (f y), IsUnit b₁ ∧ v = z * stalkPull f y b₁ ∧
          ∀ b₂ : completedAt (f y), IsUnit b₂ ∧ v = (-z) * stalkPull f y b₂ ↔ b₂ = -b₁ := by
  obtain ⟨a, ha, _, c, hn, hs, w, ⟨hg, _, _, _, _, _, _, all⟩, _⟩ := h
  refine ⟨a, ha, c, w, hn, fun t ht => ?_⟩
  obtain ⟨d₁, ⟨_, _, _, branch⟩, _⟩ := src t ht
  obtain ⟨s, ⟨_, e, b, hb, dc, z, C, hz, ez, sqz, hsigned, uniqz, ref, onCurve, _, j, ⟨hj, over, act, _⟩, _⟩, _⟩ :=
    branch hu
  have es : S.s c = s := ((e _).mp ((hs _).mpr (.inr rfl))).resolve_left hn
  subst s
  obtain ⟨ξ, eξ, value⟩ := same_point i ha dc j hj f (sq.trans (Category.id_comp _).symm)
    (A.frame (f y) hx) w hg
  refine ⟨e, b, hb, d₁, dc, z, j, ξ, C, onCurve, ez, hz, sqz, uniqz, ref, hj, over, act, hsigned, eξ, value, ?_⟩
  obtain ⟨_, _, _, _, roots⟩ := all t ht
  obtain ⟨b₁, ⟨hu₁, h₁⟩, uniq⟩ := (roots z sqz).2
  have neg := (roots (-z) (by rw [neg_sq, sqz])).2
  refine ⟨b₁, ⟨hu₁, h₁, ?_⟩, fun q hq => uniq q ⟨hq.1, hq.2.1⟩⟩
  have h₂ : IsUnit (-b₁) ∧ algebraMap (Y.presheaf.stalk y) (completedAt y) (w (α c)) =
      -z * stalkPull f y (-b₁) := ⟨hu₁.neg, by rw [map_neg, neg_mul_neg]; exact h₁⟩
  exact fun b₂ => ⟨fun h' => neg.unique h' h₂, fun eq => eq.symm ▸ h₂⟩
end

end Liu1912.Cartan
