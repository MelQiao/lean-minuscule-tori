module

public import CurveOpenModel
public import CurveExtendOpen

/-! Construction 19.3(1), Lemma 19.4(2), and Proposition 19.13.
The action is specified only over the regular open. The stabilizer
test at a point outside that open concerns the unique extension. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace Quadratic

variable {X Y : Scheme.{0}} {G : Type} [Group G] (f : Y ⟶ X)
  (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (U : X.Opens)
  (hdense : Dense (f ⁻¹ᵁ U : Set Y))
  (hconn : _root_.IsConnected (f ⁻¹ᵁ U : Set Y))
  (hcovers : ∀ x ∈ U, ∃ y : Y, f y = x)
  (het : Etale (f ∣_ U))
  (τ : G →* Aut (f ⁻¹ᵁ U).toScheme)
  (hτ : ∀ g, (τ g).asIso.hom ≫ (f ∣_ U) = f ∣_ U)
  (tor : ∀ y : f ⁻¹ᵁ U, IsClosed {(f ∣_ U) y} →
    ∀ z : f ⁻¹ᵁ U, (f ∣_ U) z = (f ∣_ U) y → ∃! g, (τ g).asIso.hom y = z)
include π hdim hdimY hdense hconn hcovers het hτ tor in
theorem extend_regular_cover :
    ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, (f ⁻¹ᵁ U).ι ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ (f ⁻¹ᵁ U).ι) ∧
      RegularPart f ρ U := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (f ≫ π)).mp inferInstance
  have : ConnectedSpace Y := by
    rw [connectedSpace_iff_univ, ← hdense.closure_eq]
    exact hconn.closure
  have := integral_of_smooth_connected π hdim.le
  have := integral_of_smooth_connected (f ≫ π) hdimY
  obtain ⟨a, ha⟩ := hconn.nonempty
  have : Nonempty U := ⟨⟨f a, ha⟩⟩
  have : IsDominant f := by
    rw [isDominant_iff]
    exact (U.isOpen.dense ⟨f a, ha⟩).mono (fun x hx => hcovers x hx)
  obtain ⟨_, _⟩ := finite_surjective_of_dominant π f hdim hdimY
  obtain ⟨ρ, hf, hr, horbit⟩ := exists_deck_of_open_orbit f
    (smooth_normal (f ≫ π) hdimY) τ hτ tor
  have reg : RegularPart f ρ U := ⟨hdense, hconn, hcovers, het, horbit⟩
  exact ⟨ρ, ⟨hf, hr, reg⟩, fun μ hμ => MonoidHom.ext fun g =>
    deck_ext_open f U (hμ.1 g) (hf g) ((hμ.2.1 g).trans (hr g).symm)⟩

variable [Finite G]
include π hdim hdimY hdense hconn hcovers het hτ tor in
theorem parameters_of_regular_cover :
    ∃! ρ : G →* Aut Y, (∀ g, (ρ g).asIso.hom ≫ f = f) ∧
      (∀ g, (f ⁻¹ᵁ U).ι ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ (f ⁻¹ᵁ U).ι) ∧
      ∀ (x : X), IsClosed {x} →
        (∃ y, f y = x) ∧ (∃ t : completedAt x, Irreducible t) ∧
        ∀ (y : Y) (hy : f y = x) (t : completedAt x), Irreducible t →
        (x ∈ U → Irreducible (completedPull f hy t)) ∧
        ∀ (s : G), s ≠ 1 → ∀ h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s,
          x ∉ U ∧
          ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y),
            ComplexDisc π x d ∧ ComplexDisc (f ≫ π) y dc ∧ d t = PowerSeries.X ∧
            dc u = PowerSeries.X ∧ Irreducible u ∧ completedPull f hy t = u ^ 2 ∧
            completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
            (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
            (∀ z, dc (completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) z) = discTwist (dc z)) ∧
            ∀ w : completedAt y, completedPull f hy t = w ^ 2 → w = u ∨ w = -u := by
  obtain ⟨ρ, ⟨hf, hr, reg⟩, _⟩ :=
    extend_regular_cover f π hdim hdimY U hdense hconn hcovers het τ hτ tor
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  refine ⟨ρ, ⟨hf, hr, fun x hx => ⟨f.surjective x, exists_parameter π hdim x hx, ?_⟩⟩,
    fun μ hμ => ?uniq⟩
  case uniq =>
    obtain ⟨a, ha⟩ := hconn.nonempty
    have : Nonempty U := ⟨⟨f a, ha⟩⟩
    exact MonoidHom.ext fun g => deck_ext_open f U (hμ.1 g) (hf g)
      ((hμ.2.1 g).trans (hr g).symm)
  intro y hy t ht
  have triv (hu : x ∈ U) (g : G) (hg : (ρ g).asIso.hom y = y) : g = 1 := by
    apply (reg.orbit y (hy.symm ▸ hu) (hy.symm ▸ hx) y rfl).unique hg
    rw [map_one]
    rfl
  constructor
  · intro hu
    obtain ⟨_, _, _, _, _, h, _⟩ := reg.ordinary π hdim hdimY hf hx y hy t ht (triv hu)
    exact h
  · intro s hs h
    exact ⟨fun hu => hs (triv hu s ((h s).mpr (.inr rfl))),
      reg.square π hdim hdimY hf hx y hy t ht s hs h⟩

end Liu1912.CurveScheme
