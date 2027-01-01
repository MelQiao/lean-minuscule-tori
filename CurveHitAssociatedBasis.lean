module

public import CurveHitTwistEquiv
public import CurveHitBasis

/-! Sections of ω^n ⊗ (Z ×^Δ V) on the affine differential basis.
Restriction of the coefficient is ordinary restriction on Z. The
condition only asks that a section restrict to its value on a subopen. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

structure TwistSection {X Z : Scheme.{0}} {V Δ : Type}
    [AddCommGroup V] [Module ℂ V] [Group Δ] (δ : Δ →* (V ≃ₗ[ℂ] V))
    (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ) where
  form : ∀ U : X.Opens, IsAffineOpen U → DifferentialFrame π U → Twist δ π σ deck n U
  restrict : ∀ U hU v S hS w (e : S ≤ U),
    restrictTwist δ π σ deck n e (form U hU v) = form S hS w

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    {δ : Δ →* (V ≃ₗ[ℂ] V)} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X}
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d} {n : ℕ}

theorem TwistSection.ext {s t : TwistSection δ π d σ deck n} (h : s.form = t.form) :
    s = t := by
  cases s
  cases t
  congr

theorem TwistSection.frame_independent (s : TwistSection δ π d σ deck n)
    {U : X.Opens} (hU : IsAffineOpen U) (v w : DifferentialFrame π U) :
    s.form U hU v = s.form U hU w :=
  (s.restrict U hU v U hU v le_rfl).symm.trans (s.restrict U hU v U hU w le_rfl)

instance twistSectionZero : Zero (TwistSection δ π d σ deck n) where
  zero :=
    { form := fun _ _ _ => 0
      restrict := by
        intro U hU v S hS w e
        unfold restrictTwist
        exact map_zero _ }

variable [Module.Finite ℂ V]

def TwistSection.tensor (s : TwistSection δ π d σ deck n) :
    BasisSection δ π d σ deck n where
  form U hU v := compareTwist δ π σ deck n (s.form U hU v)
  equiv U hU v := compareTwist_equiv δ σ deck n v le_rfl hU _
  agree U hU v W hW w S hS e f := by
    let r := DifferentialFrame.of_basis π hS (res e v.z) (v.basis S e hS)
    rw [← compareTwist_res, ← compareTwist_res, s.restrict U hU v S hS r e,
      s.restrict W hW w S hS r f]

theorem TwistSection.tensor_bijective :
    Function.Bijective (TwistSection.tensor (δ := δ) (π := π) (d := d)
      (σ := σ) (deck := deck) (n := n)) := by
  constructor
  · intro a b h
    apply TwistSection.ext
    funext U hU v
    apply compareTwist_injective δ σ deck n v le_rfl hU
    exact congrArg (fun t : BasisSection δ π d σ deck n => t.form U hU v) h
  · intro t
    choose a ha using fun U hU v =>
      compareTwist_onto δ σ deck n v le_rfl hU (t.form U hU v) (t.equiv U hU v)
    have agree : ∀ U hU v S hS w (e : S ≤ U),
        restrictTwist δ π σ deck n e (a U hU v) = a S hS w := by
      intro U hU v S hS w e
      apply compareTwist_injective δ σ deck n w le_rfl hS
      rw [compareTwist_res, ha, ha]
      exact (t.agree U hU v S hS w S hS e le_rfl).trans (restrict_self hS w _)
    refine ⟨⟨a, agree⟩, BasisSection.ext ?_⟩
    funext U hU v
    exact ha U hU v

def twistBasisEquiv (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ) :
    TwistSection δ π d σ deck n ≃ BasisSection δ π d σ deck n :=
  Equiv.ofBijective TwistSection.tensor TwistSection.tensor_bijective

end Liu1912.Cartan.Based.Hit
