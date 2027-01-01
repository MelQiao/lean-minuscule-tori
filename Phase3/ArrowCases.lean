module

public import PhaseThree
public import CurveMinPinned

/-! The three cases of Set-up 19.1. The table checks, the diagram
rotation, the integral span and all frames are supplied by earlier proofs. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory CurveScheme CurveQuotient CurveGlobal CurveWeilBase
open Target Quadratic Branch Coalgebra FreeAbelianGroup Arrow CurveScheme.FixedBase
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
  {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
  {B : P.Base} (pin : Pinned η B)
  [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
  [Finite (GroupOf η)] {X Y V : Scheme.{0}}
  {f : Y ⟶ X} {ρ : GroupOf η →* Aut Y} {U : X.Opens}
  (reg : RegularPart f ρ U) (π : X ⟶ Spec (.of ℂ))
  [Smooth π] [IsProper π] [ConnectedSpace X] [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)
  (p : V ⟶ U.toScheme) [AlgebraicGeometry.IsFinite p] [Nonempty V]
  (i : V ⟶ Y) [IsOpenImmersion i] (hi : DenseRange i) (hc : i ≫ f = p ≫ U.ι)
  (τ : GroupOf η →* Aut V) (hτ : ∀ g, i ≫ (ρ g).asIso.hom = (τ g).asIso.hom ≫ i)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (branch : ∀ y : Y, IsClosed {f y} → f y ∉ U → ∃ α : R, ExactInertia ρ y (mirror (embed η) α))

include hi hc hτ branch

theorem local_D4 {ι : Fin 4 ≃ B.support} (c : Numbered B ι D4.table)
    (size : 3 ∣ Nat.card Δ) :
    LocalStep η c Table.checked_D4 (pin.diagram_D4 c size) reg π hdim hdimY hf (span_D4 c) :=
  phase_three η c Table.checked_D4 D4.localData _ reg π hdim hdimY p i hi hc τ hτ hf
    branch (span_D4 c) Frame.D4Frame

theorem local_E6 {ι : Fin 6 ≃ B.support} (c : Numbered B ι E6.table)
    (size : 2 ∣ Nat.card Δ) :
    LocalStep η c Table.checked_E6 (pin.diagram_E6 c size) reg π hdim hdimY hf (span_E6 c) :=
  phase_three η c Table.checked_E6 E6.localData _ reg π hdim hdimY p i hi hc τ hτ hf
    branch (span_E6 c) Frame.E6Frame

end Liu1912.Cartan.Based.Xmin
