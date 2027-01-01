module

public import CurveStalkBranch

/-! Compare the actual Cartan germs without identifying two
different stalks. Deck pullback acts contravariantly on functions
and the same change of point relabels every root. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal Quadratic
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {i : V ⟶ Y} [IsOpenImmersion i] {f : Y ⟶ X} [AlgebraicGeometry.Surjective f]
    {sq : i ≫ f = q} {x : X} {F : Frame q τ D P x} {y z : Y}

def Reads (i : V ⟶ Y) [IsOpenImmersion i] (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    (sq : i ≫ f = q) (F : Frame q τ D P x) (w : P →+* Y.presheaf.stalk y) : Prop :=
  ∃ (a : V) (ha : i a = genericPoint Y), ∀ b,
    algebraMap (Y.presheaf.stalk y) Y.functionField (w b) =
      read i (𝟙 V) ha f (sq.trans (Category.id_comp q).symm) F b

variable {v : P →+* Y.presheaf.stalk y} {w : P →+* Y.presheaf.stalk z}
    {ρ : G →* Aut Y} {g : G}

theorem Reads.unique {w' : P →+* Y.presheaf.stalk y}
    (u : Reads i f sq F v) (t : Reads i f sq F w') : v = w' := by
  obtain ⟨a, ha, hv⟩ := u
  obtain ⟨b, hb, hw⟩ := t
  obtain rfl : a = b := i.isOpenEmbedding.injective (ha.trans hb.symm)
  exact RingHom.ext fun k => IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
    ((hv k).trans (hw k).symm)

theorem Reads.move (u : Reads i f sq F v) (t : Reads i f sq F w)
    (ei : i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) (hg : (ρ g).asIso.hom y = z) (k : P) :
    pointPull (ρ g).asIso.hom hg (w k) = v (g⁻¹ • k) := by
  obtain ⟨a, ha, hv⟩ := u
  obtain ⟨b, hb, hw⟩ := t
  obtain rfl : a = b := i.isOpenEmbedding.injective (ha.trans hb.symm)
  apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  rw [← genericPull_point _ hg, hv, hw]
  exact read_move i (𝟙 V) ha f _ F _ g _ ei (by simp) k

theorem Reads.move_root (u : Reads i f sq F v) (t : Reads i f sq F w)
    (ei : i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) (hg : (ρ g).asIso.hom y = z)
    {R : Type} [MulAction G R] {α : R → P} (ha : ∀ g : G, ∀ b, α (g • b) = g • α b) (a : R) :
    completedPull (ρ g).asIso.hom hg (algebraMap _ (completedAt z) (w (α (g • a)))) =
      algebraMap _ (completedAt y) (v (α a)) := by
  rw [completedPull, FormalMap.pull_affine, u.move t ei hg, ha, inv_smul_smul]


theorem Reads.rescale (uy : Reads i f sq F v) (uz : Reads i f sq F w)
    (ei : i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i) (hg : (ρ g).asIso.hom y = z)
    (hf : (ρ g).asIso.hom ≫ f = f) (hy : f y = x) (hz : f z = x)
    {R : Type} [MulAction G R] {α : R → P} (ha : ∀ g : G, ∀ b, α (g • b) = g • α b) (a : R)
    {d : completedAt x ≃+* O} {dc : completedAt y ≃+* O}
    (pull : ∀ r, dc (completedPull f hy r) = discBaseChange (d r))
    {t t' b : completedAt x} {u : completedAt y} {u' : completedAt z}
    (ht : Irreducible t) (ht' : Irreducible t')
    (hu : completedPull f hy t = u ^ 2) (hu' : completedPull f hz t' = u' ^ 2)
    (hb : algebraMap _ (completedAt y) (v (α a)) = u * completedPull f hy b) :
    ∃! c : completedAt x, ChangeUnit f hy (ρ g).asIso.hom hg u u' c ∧ t' = t * c ^ 2 ∧
      ∀ b' : completedAt x, algebraMap _ (completedAt z) (w (α (g • a))) =
        u' * completedPull f hz b' ↔ b = c * b' := by
  have dom := dc.injective.isDomain dc.toRingHom
  have inj := square_injective f hy pull
  have hn : u ≠ 0 := by
    intro zero
    apply ht.ne_zero
    apply inj
    rw [hu, zero, zero_pow (by decide : 2 ≠ 0), map_zero]
  obtain ⟨c, ⟨hc, eq⟩, uniq⟩ := transport_square f hy hz _ hg hf pull ht ht' hu hu'
  refine ⟨c, ⟨hc, eq, fun b' => ?_⟩, fun e h => uniq e ⟨h.1, h.2.1⟩⟩
  have isinj : Function.Injective (completedPull (ρ g).asIso.hom hg) :=
    (openPull (ρ g).asIso.hom hg).injective
  rw [← isinj.eq_iff, uy.move_root uz ei hg ha, hb, map_mul, hc.2,
    ← RingHom.comp_apply, pull_comp f _ f hf hz hg hy, mul_assoc,
    ← map_mul, mul_right_inj' hn, inj.eq_iff]



variable {U : X.Opens} {R : Type} [Fintype R] [MulAction G R] {α : R → P}
    {d₀ : D} {A : Atlas q τ U d₀ α} {r : ℕ} {simple : Fin r → G} {S : Roots R simple}

theorem AtBranch.read_root (hx : IsClosed {x}) (hy : f y = x)
    (H : AtBranch A i f sq S ρ y (hy.symm ▸ hx)) :
    ∃! v : P →+* Y.presheaf.stalk y, Reads i f sq (A.frame x hx) v ∧
      ∃ a : R, S.s a ≠ 1 ∧ ExactInertia ρ y (S.s a) ∧
        Irreducible (algebraMap _ (completedAt y) (v (α a))) ∧
        ∀ t, Irreducible t → ∀ u, completedPull f hy t = u ^ 2 →
          ∃! b, IsUnit b ∧ algebraMap _ (completedAt y) (v (α a)) = u * completedPull f hy b := by
  subst x
  obtain ⟨k, hk, _, a, hn, he, v, ⟨gen, _, _, irr, _, _, _, all⟩, _⟩ := H
  have read : Reads i f sq (A.frame (f y) hx) v := ⟨k, hk, gen⟩
  rw [completedPull_rfl]
  refine ⟨v, ⟨read, a, hn, he, irr, ?_⟩, fun _ h => h.1.unique read⟩
  intro t ht u hu
  obtain ⟨_, _, _, _, any⟩ := all t ht
  exact (any u hu).2


end Liu1912.Cartan
