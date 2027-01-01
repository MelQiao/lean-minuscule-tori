module

public import CurveCartanAlgebra

/-! Separate the actual quotient by W from its subalgebra of
functions invariant also under Δ. Their common discriminant is the
product over the entire root system, including negative roots. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] (η : Δ →* P.Aut)

def invariantRing {G : Type} [Group G] (χ : G →* P.Aut) : Subalgebra ℂ (Functions M) :=
  letI := action χ
  letI := action_comm χ
  FixedPoints.subalgebra ℂ (Functions M) G

abbrev weylRing (P : RootPairing R ℂ M N) := invariantRing P.weylGroup.subtype

abbrev fullRing := invariantRing (symmetries η)

theorem full_le : fullRing η ≤ weylRing P := by
  intro x hx w
  change ∀ g, transport (symmetries η g) x = x at hx
  change transport w.val x = x
  rw [← restrict_action η w, hx]

def restrictFull : fullRing η →ₐ[ℂ] weylRing P :=
  Subalgebra.inclusion (full_le η)

variable [Fintype R]

def allRoots (P : RootPairing R ℂ M N) : Functions M := ∏ a, linearRoot P a

theorem allRoots_fixed {G : Type} [Group G] (χ : G →* P.Aut) :
    allRoots P ∈ invariantRing χ := by
  intro g
  change transport (χ g) (∏ a, linearRoot P a) = ∏ a, linearRoot P a
  simp only [map_prod, ← transport_root χ]
  exact Equiv.prod_comp (χ g).indexEquiv (linearRoot P)

def weylDisc (P : RootPairing R ℂ M N) : weylRing P :=
  ⟨allRoots P, allRoots_fixed P.weylGroup.subtype⟩

def disc : fullRing η := ⟨allRoots P, allRoots_fixed (symmetries η)⟩

theorem disc_restrict : restrictFull η (disc η) = weylDisc P := rfl

theorem disc_product :
    algebraMap (fullRing η) (Functions M) (disc η) = ∏ a, linearRoot P a := rfl

omit [Fintype R] in
theorem integral [Finite (GroupOf η)] :
    Algebra.IsIntegral (fullRing η) (Functions M) := by
  let _ := action (symmetries η)
  let _ := action_comm (symmetries η)
  exact Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℂ (Functions M) (GroupOf η))
    (Functions M) (GroupOf η)

omit [Fintype R] in
theorem equivariant (g : GroupOf η) (b : R) :
    letI := indices η
    letI := action (symmetries η)
    linearRoot P (g • b) = g • linearRoot P b :=
  transport_root (symmetries η) g b

theorem linear_equations : equations (relations P) (linearRoot P) :=
  coordinate_equations (SymmetricAlgebra.ι ℂ M).toAddMonoidHom

end Liu1912.Cartan.Based
