module

public import CurveIntegralQuotient
public import CurveQuotientLocal

/-! Local geometry at the integral label λ ∈ Hom(ℤΦ,ℤ).
Both pullbacks refer to the quotient for these labels on the
very same scheme as in the coordinate comparison. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open AlgebraicGeometry CategoryTheory Limits CurveScheme CurveFibre CurveQuotient
open FreeAbelianGroup
open Quadratic

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] (η : Δ →* P.Aut)
    {B : P.Base} {n r : ℕ} [NeZero n] {m : ℤ}
    {ι : Fin r ≃ B.support} {T : Table n r m}
    [P.IsCrystallographic] [P.IsRootSystem] [Fintype R] [P.IsReduced]
    (c : Numbered B ι T) (h : T.Checked)
    {X Y : Scheme.{0}} (ρ : GroupOf η →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
    [Finite (GroupOf η)] [IsAffineHom f]
    (y : Y) (π : X ⟶ Spec (.of ℂ)) (d : completedAt (f y) ≃+* O)
    (dc : completedAt y ≃+* O)

local notation "ell" => (toBase ρ f hf (Fin n))
local notation "lam" => (relabel ρ f hf (integralLabels c h))
local notation "pt" => (point η c h ρ f hf y rfl)


def integralRead (a : Integral P) :
    letI := labelAction η c h
    CurveFibre.Functions ell (f y) →+* completedAt y :=
  letI := labelAction η c h
  (completedPull (lam a) (show (lam a) y = (pt a).val from rfl)).comp
    (Pi.evalRingHom _ (pt a))

theorem read_label (i : Fin n) :
    letI := labelAction η c h
    integralRead η c h ρ f hf y (integralLabels c h i) = read ρ f hf y i := by
  let _ := labelAction η c h
  exact congrArg (read ρ f hf y) ((integralLabels c h).symm_apply_apply i)

def IntegralMaps (a : Integral P) (low high : O →+* O) : Prop :=
  letI := labelAction η c h
  ∃ z : completedAt (lam a y) ≃+* O, ComplexDisc (ell ≫ π) (lam a y) z ∧
    (∀ b, z (completedPull ell (pt a).property b) = low (d b)) ∧
    ∀ v, dc (stalkPull (lam a) y v) = high (z v)

theorem integral_maps (i : Fin n) (low high : O →+* O) :
    letI := labelAction η c h
    IntegralMaps η c h ρ f hf y π d dc (integralLabels c h i) low high ↔
      TwoMaps ρ f hf y i π d dc low high := by
  let _ := labelAction η c h
  exact iff_of_eq (congrArg (fun j => TwoMaps ρ f hf y j π d dc low high)
    ((integralLabels c h).symm_apply_apply i))

theorem integral_ordinary (H : letI := labelAction η c h; Ordinary ρ f hf (Fin n) y π d dc) :
    Function.Bijective (point η c h ρ f hf y rfl) ∧
    ∀ a, IntegralMaps η c h ρ f hf y π d dc a (RingHom.id O) (RingHom.id O) := by
  let _ := labelAction η c h
  refine ⟨H.bijective.comp (integralLabels c h).symm.bijective, fun a => ?_⟩
  obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
  exact (integral_maps η c h ρ f hf y π d dc i _ _).mpr (H.maps i)

set_option maxHeartbeats 1200000 in
theorem integral_reflected (s : GroupOf η)
    (H : letI := labelAction η c h; Reflected ρ f hf (Fin n) y π d dc s) :
    letI := labelAction η c h
    letI := natural η
    Function.Surjective pt ∧
    (∀ a b, pt a = pt b ↔ a = b ∨ a = s • b) ∧
    (∀ a : Integral P, s • a = a →
      IntegralMaps η c h ρ f hf y π d dc a (RingHom.id O) discBaseChange) ∧
    (∀ a : Integral P, s • a ≠ a →
      IntegralMaps η c h ρ f hf y π d dc a discBaseChange (RingHom.id O)) ∧
    ∀ a : Integral P, ∀ v, dc (integralRead η c h ρ f hf y (s • a) v) =
      discTwist (dc (integralRead η c h ρ f hf y a v)) := by
  let _ := labelAction η c h
  let _ := natural η
  have act (i : Fin n) : s • (integralLabels c h i) = integralLabels c h (s • i) :=
    (integral_label_equivariant c h η s i).symm
  refine ⟨H.onto.comp (integralLabels c h).symm.surjective, ?_, ?_, ?_, ?_⟩
  · intro a b
    obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
    obtain ⟨j, rfl⟩ := (integralLabels c h).surjective b
    rw [act, point_label, point_label, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    exact H.same i j
  · intro a
    obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
    rw [act, Equiv.apply_eq_iff_eq, integral_maps]
    exact H.fixed i
  · intro a
    obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
    rw [act, ne_eq, Equiv.apply_eq_iff_eq, integral_maps]
    exact H.moved i
  · intro a v
    obtain ⟨i, rfl⟩ := (integralLabels c h).surjective a
    rw [act, read_label, read_label, H.conjugate]

end Liu1912.Cartan.Based.Xmin
