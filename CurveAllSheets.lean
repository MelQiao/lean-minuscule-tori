module

public import CurveCompatibleCover
public import CurveEtaleSplit
public import CurveEtaleTranslate

/-! A point z may be prescribed before the cameral point y.
The latter picks one translate of the disc at z, even when the two
points lie on different sheets. Keep the same t and all of its roots. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme.FixedBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CurveQuotient CurveSpec Quadratic
open IsLocalRing
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {X Y V Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {π : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType π] {f : Y ⟶ X}
    [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    {G : Type} [Group G] [Finite G] {ρ : G →* Aut Y}
    {hf : ∀ g, (ρ g).asIso.hom ≫ f = f}
    {n r : ℕ} [NeZero n] {k : ℤ} {T : Table n r k} [MulAction G (Fin n)]
    [MulAction.IsPretransitive G (Fin n)] {simple : Fin r → G}
    {U : X.Opens} {p : V ⟶ U.toScheme} {i : V ⟶ Y} {τ : G →* Aut V}
    {p₀ : Z ⟶ X} {aux : Y ⟶ Z} {proj : V ⟶ Z}

variable {Δ : Type} [Group Δ]

def AllSheets (π : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType π]
    (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f]
    (ρ : G →* Aut Y) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (p : V ⟶ U.toScheme) (i : V ⟶ Y) (τ : G →* Aut V)
    (p₀ : Z ⟶ X) (aux : Y ⟶ Z) (proj : V ⟶ Z)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ p₀ = p₀)
    (T : Table n r k) (simple : Fin r → G) (x : X) (t : completedAt x) : Prop :=
  ∃! d : completedAt x ≃+* O, ComplexDisc π x d ∧ d t = PowerSeries.X ∧
    ∀ (z : Z) (hz : p₀ z = x), ∃! dz : completedAt z ≃+* O, ∃ A : EtaleChoice π p₀ hz d dz,
      IsIso (Sigma.desc (f := fun _ : Δ => space O)
        (deckSheet p₀ σ deck (formalDisc d) (formalDisc dz) A.over)) ∧
      (∃! a : space O ⟶ Z, a ≫ p₀ = formalDisc d ∧ a (closedPoint O) = z) ∧
      ∀ (y : Y) (hy : f y = x), ∃! g : Δ, ∃ e : (σ g).asIso.hom z = aux y,
        (g = 1 ↔ aux y = z) ∧
        let dw := (openPull (σ g).asIso.hom e).trans dz
        formalDisc dw = formalDisc dz ≫ (σ g).asIso.hom ∧
        puncturedDisc dw = puncturedDisc dz ≫ (σ g).asIso.hom ∧
        basePoint dw = basePoint dz ≫ (σ g).asIso.hom ∧
        (x ∈ U → OrdinaryOver π f ρ hf p i aux proj n t d dw hy rfl) ∧
        (x ∉ U → RamifiedOver π f ρ hf p i τ aux proj T simple t d dw hy rfl)

variable [Etale p₀] (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ p₀ = p₀)
    (tor : ∀ z : Z, IsClosed {p₀ z} → ∀ w : Z, p₀ w = p₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

include deck tor in
theorem OnDiagram.all_sheets {x : X} {t : completedAt x}
    (base : aux ≫ p₀ = f) (hx : IsClosed {x})
    (H : OnDiagram π f ρ hf p i τ p₀ aux proj T simple x t) :
    AllSheets π f ρ hf p i τ p₀ aux proj σ deck T simple x t := by
  obtain ⟨d, ⟨hd, ht, over⟩, _⟩ := H
  refine ⟨d, ⟨hd, ht, fun z hz => ?_⟩, fun d' e => e.1.unique hd e.2.1 ht⟩
  obtain ⟨dz, ⟨A, ua, _⟩, _⟩ := over z hz
  refine ⟨dz, ⟨A, A.split σ deck tor, ua, fun y hy => ?_⟩,
    fun _ h => h.choose.unique A⟩
  have hw : p₀ (aux y) = x := by rw [← Scheme.Hom.comp_apply, base, hy]
  obtain ⟨g, e, uniq⟩ := tor z (hz.symm ▸ hx) (aux y) (hw.trans hz.symm)
  obtain ⟨B, hf', hp, hb⟩ := A.translate hw (σ g).asIso (deck g) e
  obtain ⟨dw, ⟨C, _, test⟩, _⟩ := over (aux y) hw
  obtain rfl := C.unique B
  refine ⟨g, ⟨e, ⟨?_, ?_⟩, hf', hp, hb, test y hy rfl⟩, fun k hk => uniq k hk.choose⟩
  · rintro rfl
    rw [← e, map_one]
    rfl
  · intro he
    exact (uniq 1 (by change (σ 1).asIso.hom z = aux y; rw [he, map_one]; rfl)).symm

end Liu1912.CurveScheme.FixedBase

