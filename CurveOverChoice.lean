module

public import CurveEtaleFactor
public import CurveAnySign

/-! Simultaneous maps to the base and to the chosen diagram sheet.
The map to the regular pair space at a branch is punctured. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
open AlgebraicGeometry CategoryTheory CurveQuotient CurveSpec Quadratic
open IsLocalRing
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {X Y V Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Spec (.of ℂ)} [Smooth π] {f : Y ⟶ X}
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Smooth (f ≫ π)]
    {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
    {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
    {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)] {simple : Fin r → G}
    {U : X.Opens} {p : V ⟶ U.toScheme} {i : V ⟶ Y} [IsOpenImmersion i] {τ : G →* Aut V}
    {p₀ : Z ⟶ X} {aux : Y ⟶ Z} {proj : V ⟶ Z}
    {x : X} {z : Z} {hz : p₀ z = x} {d : completedAt x ≃+* O} {dz : completedAt z ≃+* O}
    {y : Y} (hy : f y = x) (ea : aux y = z)
    (A : EtaleChoice π p₀ hz d dz) (base : aux ≫ p₀ = f) (ep : i ≫ aux = proj)

def OrdinaryOver (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (p : V ⟶ U.toScheme) (i : V ⟶ Y) (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (n : ℕ) [NeZero n] [MulAction G (Fin n)] [MulAction.IsPretransitive G (Fin n)]
    (t : completedAt x) (d : completedAt x ≃+* O) (dz : completedAt z ≃+* O)
    (hy : f y = x) (ea : aux y = z) : Prop :=
  (∀ g, (ρ g).asIso.hom y = y → g = 1) ∧
  let u := completedPull f hy t
  Irreducible u ∧ ∃! w : completedAt y ≃+* O, ComplexDisc (f ≫ π) y w ∧ w u = PowerSeries.X ∧
    (∀ a, w (completedPull f hy a) = d a) ∧
    (∀ a, w (completedPull aux ea a) = dz a) ∧
    formalDisc w ≫ aux = formalDisc dz ∧
    (∃! j : space O ⟶ V, j ≫ i = formalDisc w ∧ j ≫ p ≫ U.ι = formalDisc d ∧
      j ≫ proj = formalDisc dz) ∧
    OrdinaryOn (n := n) π f ρ hf y (hy.symm ▸ d) w ∧
    ∃ J : Ordinary ρ f hf (Fin n) y π (hy.symm ▸ d) w, OrdinaryWeil π f ρ hf y J

def RamifiedOver (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V) (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (T : Table n r k) (simple : Fin r → G)
    (t : completedAt x) (d : completedAt x ≃+* O) (dz : completedAt z ≃+* O)
    (hy : f y = x) (ea : aux y = z) : Prop :=
  (∃ u, completedPull f hy t = u ^ 2) ∧
  ∃! s : G, s ≠ 1 ∧ Table.IsReflection simple s ∧
    ∃ (e : ExactInertia ρ y s) (b : Branch T) (hb : ∀ j, s • j = b.s j),
    ∀ u, completedPull f hy t = u ^ 2 →
    Irreducible u ∧ u ≠ -u ∧ completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) u = -u ∧
    (∀ v, completedPull f hy t = v ^ 2 ↔ v = u ∨ v = -u) ∧
    ∃! w : completedAt y ≃+* O, ComplexDisc (f ≫ π) y w ∧ w u = PowerSeries.X ∧
      (∀ a, w (completedPull f hy a) = discBaseChange (d a)) ∧
      (∀ a, w (completedPull aux ea a) = discBaseChange (dz a)) ∧
      (∀ a, w (completedPull (ρ s).asIso.hom ((e _).mpr (.inr rfl)) a) = discTwist (w a)) ∧
      formalDisc w ≫ aux = Spec.map (CommRingCat.ofHom discBaseChange) ≫ formalDisc dz ∧
      (∀ j : space O ⟶ V, j ≫ i ≠ formalDisc w) ∧
      (∃! j : space L ⟶ V, j ≫ i = puncturedDisc w ∧
         j ≫ p ≫ U.ι = CurveSpec.base K L ≫ basePoint d ∧
         j ≫ proj = CurveSpec.base K L ≫ basePoint dz ∧ j ≫ (τ s).asIso.hom = conjugation ≫ j) ∧
      RamifiedOn π f ρ hf y b s (hy.symm ▸ d) w hb ∧
      ∃ J : Reflected ρ f hf (Fin n) y π (hy.symm ▸ d) w s, RamifiedWeil π f ρ hf y b hb J

variable {t : completedAt x} [Nonempty V] (hdim : topologicalKrullDim X = 1)
    (hi : i ≫ f = p ≫ U.ι) (hiτ : ∀ a, i ≫ (ρ a).asIso.hom = (τ a).asIso.hom ≫ i)
    (H : ForParameter π f ρ hf p i τ T simple x t) (ht : d t = PowerSeries.X)

include H ht A base ep in
omit [Smooth (f ≫ π)] [Nonempty V] in
theorem ForParameter.ordinary_over (hx : x ∈ U) :
    OrdinaryOver π f ρ hf p i aux proj n t d dz hy ea := by
  obtain ⟨d', ⟨hd', ht', src⟩, _⟩ := H
  obtain rfl := hd'.unique A.base ht' ht
  obtain ⟨triv, irr, w, ⟨above, hw, pull, _, jdata, C, J, W⟩, _⟩ := (src y hy).1 hx
  obtain ⟨ha, disc, _, sec⟩ := A.ordinary (i := i) (proj := proj) base hy ea pull
  obtain ⟨j, ⟨hj, hjp, _⟩, _⟩ := jdata
  exact ⟨triv, irr, w, ⟨above, hw, pull, ha, disc,
    ⟨j, ⟨hj, hjp, sec ep j hj⟩, fun k h => (cancel_mono i).mp (h.1.trans hj.symm)⟩, C, J, W⟩,
    fun v hv => hv.1.unique above hv.2.1 hw⟩

include H ht A base ep hi hiτ hdim in
theorem ForParameter.ramified_over (reg : RegularPart f ρ U) (hx : IsClosed {x}) (hn : x ∉ U) :
    RamifiedOver π f ρ hf p i τ aux proj T simple t d dz hy ea := by
  obtain ⟨d', ⟨hd', ht', src⟩, _⟩ := H.every_square π f hdim ρ hf p i hi τ hiτ reg hx hn
  obtain rfl := hd'.unique A.base ht' ht
  obtain ⟨ex, s, ⟨ns, refl, e, b, hb, all⟩, _⟩ := src y hy
  refine ⟨ex, s, ⟨ns, refl, e, b, hb, fun u hu => ?_⟩, ?_⟩
  · obtain ⟨irr, ne, sign, w, ⟨C, hw, _, miss, jdata, B, J, W⟩, _⟩ := all u hu
    cases hy
    rw [completedPull_rfl] at hu ⊢
    have pull : ∀ a, w (completedPull f (rfl : f y = f y) a) = discBaseChange (d' a) := by
      rw [completedPull_rfl]
      exact C.pull
    obtain ⟨ha, disc, _, sec⟩ := A.ramified (i := i) (proj := proj) base rfl ea pull
    obtain ⟨j, ⟨hj, hjp, hjτ, _⟩, _⟩ := jdata
    refine ⟨irr, ne, sign, ?_, w, ⟨C.above, hw, C.pull, ha, C.inertia, disc, miss,
      ⟨j, ⟨hj, hjp, sec ep j hj, hjτ⟩, fun k h => (cancel_mono i).mp (h.1.trans hj.symm)⟩,
      B, J, W⟩, fun v hv => hv.1.unique C.above hv.2.1 hw⟩
    have dom := w.injective.isDomain w.toRingHom
    intro v
    rw [hu, eq_comm (a := u ^ 2), sq_eq_sq_iff_eq_or_eq_neg]
  · rintro a ⟨hna, _, e', _⟩
    exact ((e _).mp ((e' _).mpr (.inr rfl))).resolve_left hna


end Liu1912.CurveScheme.FixedBase
