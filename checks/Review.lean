import PhaseOneWeights

/-! Independent source-side checks against Liu v3, pp. 369–372 and 384.
The regular cover, its smooth proper model, its reflection stabilizers
and the numbered pinned root data are inputs in all three cases.
The two opposite pairs use zero-based indices. A nontrivial multiplier
on either projected unit is detected even if character products cancel. -/

noncomputable section
namespace IndependentPhaseOne

open Liu1912 Liu1912.Cartan.Based Liu1912.Cartan.Based.Xmin Liu1912.CurveScheme
open Liu1912.CurveQuotient AlgebraicGeometry CategoryTheory Liu1912.Quadratic

set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false

section
variable {R M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] [Finite Δ] (η : Δ →* P.Aut)
  {B : P.Base} (pin : Pinned η B)
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  {X Y V : Scheme.{0}} {f : Y ⟶ X} {ρ : GroupOf η →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ α : R, ExactInertia ρ y (mirror (embed η) α))

include pin hi hc hτ branch

theorem D4C3 {ι : Fin 4 ≃ B.support} (c : Numbered B ι D4.table) (hd : Nat.card Δ = 3) :
    letI := finite_group η B ι
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c Table.checked_D4
    letI := transitive η c Table.checked_D4 (pin.diagram_D4 c (by rw [hd]))
    Liu1912.CurveScheme.SourceComparison π p i τ hf (walls (embed η) B ι) D4.table := by
  have := finite_group η B ι
  let _ := labelAction η c Table.checked_D4
  exact (Liu1912.Cartan.Based.Xmin.phase_one η c Table.checked_D4 D4.localData
    (pin.diagram_D4 c (by rw [hd]))
    reg π hdim hdimY p i hi hc τ hτ hf branch).2

theorem D4S3 {ι : Fin 4 ≃ B.support} (c : Numbered B ι D4.table) (hd : Nat.card Δ = 6) :
    letI := finite_group η B ι
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c Table.checked_D4
    letI := transitive η c Table.checked_D4 (pin.diagram_D4 c (by rw [hd]; decide))
    (∃ δ : Δ, ∀ t, (SemidirectProduct.inr δ : GroupOf η) • t = D4.swap t) ∧
    Liu1912.CurveScheme.SourceComparison π p i τ hf (walls (embed η) B ι) D4.table := by
  have := finite_group η B ι
  let _ := labelAction η c Table.checked_D4
  obtain ⟨δ, e⟩ := pin.swap_D4 c (by rw [hd])
  refine ⟨⟨δ, Liu1912.Cartan.Based.Xmin.swap η c δ e⟩, ?_⟩
  exact (Liu1912.Cartan.Based.Xmin.phase_one η c Table.checked_D4 D4.localData
    (pin.diagram_D4 c (by rw [hd]; decide))
    reg π hdim hdimY p i hi hc τ hτ hf branch).2

theorem E6C2 {ι : Fin 6 ≃ B.support} (c : Numbered B ι E6.table) (hd : Nat.card Δ = 2) :
    letI := finite_group η B ι
    letI := (reg.curves π hdim hdimY).1
    letI := (reg.curves π hdim hdimY).2.1
    letI := (reg.curves π hdim hdimY).2.2.1
    letI := (reg.curves π hdim hdimY).2.2.2
    letI := labelAction η c Table.checked_E6
    letI := transitive η c Table.checked_E6 (pin.diagram_E6 c (by rw [hd]))
    Liu1912.CurveScheme.SourceComparison π p i τ hf (walls (embed η) B ι) E6.table := by
  have := finite_group η B ι
  let _ := labelAction η c Table.checked_E6
  exact (Liu1912.Cartan.Based.Xmin.phase_one η c Table.checked_E6 E6.localData
    (pin.diagram_E6 c (by rw [hd]))
    reg π hdim hdimY p i hi hc τ hτ hf branch).2

end

theorem d_pair : D4.table.s 0 1 = 1 ∧ D4.table.s 0 22 = 22 ∧
    ∀ i, D4.table.label 1 i + D4.table.label 22 i = 0 := by decide +kernel

theorem e_pair : E6.table.s 0 1 = 1 ∧ E6.table.s 0 52 = 52 ∧
    ∀ i, E6.table.label 1 i + E6.table.label 52 i = 0 := by decide +kernel

theorem noShift {F E : Type} [Field F] [CommRing E] [Algebra F E] [Algebra F L]
    (a : Eˣ) (f : E →ₐ[F] L) (z : L) (hz : z ≠ 1) :
    f a.val ≠ z * f a.val := by
  intro h
  exact hz ((a.isUnit.map f).mul_left_inj.mp (h.symm.trans (one_mul _).symm))

end IndependentPhaseOne

#check IndependentPhaseOne.D4C3
#print axioms IndependentPhaseOne.D4C3
#check IndependentPhaseOne.D4S3
#print axioms IndependentPhaseOne.D4S3
#check IndependentPhaseOne.E6C2
#print axioms IndependentPhaseOne.E6C2
#check IndependentPhaseOne.d_pair
#print axioms IndependentPhaseOne.d_pair
#check IndependentPhaseOne.e_pair
#print axioms IndependentPhaseOne.e_pair
#check IndependentPhaseOne.noShift
#print axioms IndependentPhaseOne.noShift
