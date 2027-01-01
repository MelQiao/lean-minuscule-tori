module

public import CurveWeylFibre

/-! Over C the fibre is a torsor for W ⋊ Δ, including the full
triality group. First compare the two auxiliary points, then the
Cartan vectors over a single auxiliary point. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {x : X} (F : Pair η π base E x)
    [P.IsCrystallographic] [P.IsReduced] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    (e : F.affinePairs)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)
    (y : V) (hy : q y ∈ F.U) (hx : IsClosed {q y})

include B ι e hy hx in
theorem Pair.free [LocallyOfFiniteType (q ≫ π)] (hc : IsClosed {y})
    (g : GroupOf η) (hg : (τ g).asIso.hom y = y) : g = 1 := by
  have h : diagram η g = 1 := by
    apply E.free (E.map y) (by rw [← Scheme.Hom.comp_apply, E.base]; exact hx)
    rw [← Scheme.Hom.comp_apply, ← E.move, Scheme.Hom.comp_apply, hg]
  have mem : g ∈ (embed η).range := by
    rw [full_image B ι (embed η), ← kernel]
    exact h
  obtain ⟨w, rfl⟩ := mem
  rw [F.aux_free B ι e y hy hc w hg, map_one]

include B ι e tor hy hx in
theorem Pair.trans [AlgebraicGeometry.IsFinite d₀] (z : V) (hz : q z = q y) :
    ∃ g : GroupOf η, (τ g).asIso.hom y = z := by
  obtain ⟨δ, hδ, _⟩ := tor (E.map y)
    (by rw [← Scheme.Hom.comp_apply, E.base]; exact hx) (E.map z)
    (by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, E.base, hz])
  obtain ⟨g, rfl⟩ := onto η δ
  have e₀ : q ((τ g).asIso.hom y) ∈ F.U := by rw [← Scheme.Hom.comp_apply, base]; exact hy
  have e₁ : E.map z = E.map ((τ g).asIso.hom y) := by
    rw [← Scheme.Hom.comp_apply, E.move, Scheme.Hom.comp_apply, hδ]
  obtain ⟨w, hw⟩ := F.aux_trans B ι e _ z e₀ (hz.symm ▸ hy) e₁
  exact ⟨embed η w * g, by rw [map_mul]; exact hw⟩

include B ι e tor hy hx in
theorem Pair.torsor [LocallyOfFiniteType (q ≫ π)] [AlgebraicGeometry.IsFinite d₀]
    (hc : IsClosed {y}) (z : V) (hz : q z = q y) :
    ∃! g : GroupOf η, (τ g).asIso.hom y = z := by
  let _ := pointAction τ
  obtain ⟨g, hg⟩ := F.trans B ι e tor y hy hx z hz
  refine ⟨g, hg, fun k hk => ?_⟩
  have h : (g⁻¹ * k) • y = y := by
    rw [mul_smul, show k • y = z from hk, ← show g • y = z from hg, inv_smul_smul]
  exact (inv_mul_eq_one.mp (F.free B ι e y hy hx hc _ h)).symm

end Liu1912.Cartan.Based
