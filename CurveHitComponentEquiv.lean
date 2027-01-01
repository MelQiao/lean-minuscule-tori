module

public import CurveHitDifferential

/-! The two conditions on a component are precisely matching of tensor
sections on common affine opens and equivariance for the deck pullback.
The tensor side has no transition function in its definition. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct KaehlerDifferential
open DifferentialAtlas

variable {X Z : Scheme.{0}} {Δ V : Type} [Group Δ] [AddCommGroup V] [Module ℂ V]
    (π : X ⟶ Spec (.of ℂ)) {d : Z ⟶ X} (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ)
    {U W S : X.Opens}

def deckAlg (U : X.Opens) (g : Δ) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    Γ(Z, d ⁻¹ᵁ U) →ₐ[ℂ] Γ(Z, d ⁻¹ᵁ U) :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  ⟨deckMap σ (stable_preimage σ d deck U) g, deck_constants π d U σ deck g⟩

def deckLine (U : X.Opens) (g : Δ) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    Line π d n U →ₗ[ℂ] Line π d n U :=
  letI := (constants π U).toAlgebra
  letI := (d.app U).hom.toAlgebra
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  tensorMap (C := Γ(X, U)) n (LinearMap.id (R := Γ(X, U)) (M := Ω[Γ(X, U)⁄ℂ]))
    (deckAlg π σ deck U g) (PairGlue.Section.pull_base (σ := σ) (deck := deck) U g)

def pull (g : Δ) (t : Form π d n V U) : Form π d n V U :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  (deckLine π σ deck n U g).lTensor V t

def act (d : Z ⟶ X) (h : V ≃ₗ[ℂ] V) (t : Form π d n V U) : Form π d n V U :=
  letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  h.toLinearMap.rTensor (Line π d n U) t

theorem deck_write (g : Δ) (e : S ≤ U) (v : DifferentialFrame π U)
    (a : Γ(Z, d ⁻¹ᵁ S)) :
    deckLine π σ deck n S g (writeLine π d n e v a) = writeLine π d n e v
      (deckMap σ (stable_preimage σ d deck S) g a) := by
  let _ := (constants π S).toAlgebra
  let _ := (d.app S).hom.toAlgebra
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  exact tensorMap_pure (C := Γ(X, S)) n (LinearMap.id (R := Γ(X, S)) (M := Ω[Γ(X, S)⁄ℂ]))
    (deckAlg π σ deck S g) (PairGlue.Section.pull_base (σ := σ) (deck := deck) S g)
    a (D ℂ Γ(X, S) (res e v.z))

variable {π}

theorem ratio_on (v : DifferentialFrame π U) (w : DifferentialFrame π W)
    (e : S ≤ U) (f : S ≤ W) (hS : IsAffineOpen S) :
    ∃! u : Γ(X, S)ˣ, DifferentialAtlas.read w f u.val = DifferentialAtlas.read v e 1 := by
  let _ := (constants π S).toAlgebra
  obtain ⟨a, ha⟩ := w.basis S f hS
  obtain ⟨b, hb⟩ := v.basis S e hS
  have ee (u : Γ(X, S)ˣ) :
      DifferentialAtlas.read w f u.val = DifferentialAtlas.read v e 1 ↔ a u.val = b 1 := by
    unfold DifferentialAtlas.read res
    rw [← ha, ← hb, one_smul, ← map_smul, smul_eq_mul, mul_one]
  simp_rw [ee]
  exact frame_unit a b

structure TensorSection (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π)
    (n : ℕ) where
  form : ∀ x, Form π d n V (F.U x)
  equiv : ∀ x g, pull π σ deck n g (form x) = act π n d (δ g) (form x)
  agree : ∀ x y (S : X.Opens), IsAffineOpen S → ∀ (e : S ≤ F.U x) (f : S ≤ F.U y),
    restrictForm π d n V e (form x) = restrictForm π d n V f (form y)

variable [Module.Finite ℂ V]

theorem pull_iff (v : DifferentialFrame π U) (hU : IsAffineOpen U) (t : Form π d n V U)
    (g : Δ) (h : V ≃ₗ[ℂ] V) :
    pull π σ deck n g t = act π n d h t ↔ ∀ l, deckMap σ (stable_preimage σ d deck U) g
      (coord d n V v hU t l) = coord d n V v hU t (l.comp h.toLinearMap) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  rw [pull, act, equivariance_iff]
  apply forall_congr'
  intro l
  rw [coord_spec d n V v hU, coord_spec d n V v hU, deck_write,
    (write_bijective d n v le_rfl hU).injective.eq_iff]

theorem overlap_iff (d : Z ⟶ X) (v : DifferentialFrame π U) (w : DifferentialFrame π W)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (t : Form π d n V U) (s : Form π d n V W)
    (e : S ≤ U) (f : S ≤ W) (hS : IsAffineOpen S) (u : Γ(X, S)ˣ)
    (hu : DifferentialAtlas.read w f u.val = DifferentialAtlas.read v e 1) :
    restrictForm π d n V e t = restrictForm π d n V f s ↔
      ∀ l, res (d.preimage_mono f) (coord d n V w hW s l) =
        (d.app S u.val) ^ n * res (d.preimage_mono e) (coord d n V v hU t l) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  rw [← (test V (Line π d n S)).injective.eq_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro l
  rw [restrict_coord d n V v hU, restrict_coord d n V w hW, write_iff d n v w e f hS u hu]

variable {σ deck n} {δ : Δ →* (V ≃ₗ[ℂ] V)} {F : DifferentialAtlas π}

def TensorSection.component (t : TensorSection δ π d σ deck F n) :
    Component δ π d σ deck F n where
  coeff x := coord d n V (F.frame x) (F.affine x) (t.form x)
  equiv x g := (pull_iff σ deck n _ _ _ g (δ g)).mp (t.equiv x g)
  weight x y S hS e f u hu := (overlap_iff n d _ _ _ _ _ _ e f hS u hu).mp
    (t.agree x y S hS e f)

def Component.tensor (c : Component δ π d σ deck F n) :
    TensorSection δ π d σ deck F n where
  form x := (coord d n V (F.frame x) (F.affine x)).symm (c.coeff x)
  equiv x g := by
    apply (pull_iff σ deck n (F.frame x) (F.affine x) _ g (δ g)).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact c.equiv x g
  agree x y S hS e f := by
    obtain ⟨u, hu, -⟩ := ratio_on (F.frame x) (F.frame y) e f hS
    apply (overlap_iff n d (F.frame x) (F.frame y) (F.affine x) (F.affine y)
      _ _ e f hS u hu).mpr
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact c.weight x y S hS e f u hu

def componentEquiv (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F : DifferentialAtlas π)
    (n : ℕ) : TensorSection δ π d σ deck F n ≃ Component δ π d σ deck F n where
  toFun := TensorSection.component
  invFun := Component.tensor
  left_inv t := by
    cases t
    simp only [TensorSection.component, Component.tensor, LinearEquiv.symm_apply_apply]
  right_inv c := by
    cases c
    simp only [TensorSection.component, Component.tensor, LinearEquiv.apply_symm_apply]

end Liu1912.Cartan.Based.Hit
