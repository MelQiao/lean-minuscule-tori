module

public import CurveHitAtlasEquiv

/-! Equivariant tensor sections on the basis of affine opens admitting
a differential frame. Frames label the basis. The actual tensor on an
open is independent of its label. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas TopologicalSpace

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X} {n : ℕ}
    {U W S : X.Opens} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {δ : Δ →* (V ≃ₗ[ℂ] V)} {F : DifferentialAtlas π}

theorem framed_basis [CompactSpace X] (F : DifferentialAtlas π) (x : X) (hx : x ∈ W) :
    ∃ U : X.Opens, x ∈ U ∧ U ≤ W ∧ IsAffineOpen U ∧ Nonempty (DifferentialFrame π U) := by
  obtain ⟨y, hy⟩ := Opens.mem_iSup.mp (F.cover W hx)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hu⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hy (F.U y ⊓ W).isOpen
  have e : U ≤ F.U y := fun _ hz => (hu hz).1
  exact ⟨U, hxU, (fun _ hz => (hu hz).2), hU, ⟨DifferentialFrame.of_basis π hU
    (res e (F.frame y).z) ((F.frame y).basis U e hU)⟩⟩

structure BasisSection (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (n : ℕ) where
  form : ∀ U : X.Opens, IsAffineOpen U → DifferentialFrame π U → Form π d n V U
  equiv : ∀ U hU v g, pull π σ deck n g (form U hU v) = act π n d (δ g) (form U hU v)
  agree : ∀ U hU v W hW w (S : X.Opens), IsAffineOpen S → ∀ (e : S ≤ U) (f : S ≤ W),
    restrictForm π d n V e (form U hU v) = restrictForm π d n V f (form W hW w)

theorem BasisSection.ext {a b : BasisSection δ π d σ deck n} (h : a.form = b.form) : a = b := by
  cases a
  cases b
  congr

def BasisSection.atlas (b : BasisSection δ π d σ deck n) (F : DifferentialAtlas π) :
    TensorSection δ π d σ deck F n where
  form x := b.form (F.U x) (F.affine x) (F.frame x)
  equiv x := b.equiv (F.U x) (F.affine x) (F.frame x)
  agree x y := b.agree (F.U x) (F.affine x) (F.frame x) (F.U y) (F.affine y) (F.frame y)

variable [Module.Finite ℂ V]

theorem restrict_self (hU : IsAffineOpen U) (v : DifferentialFrame π U)
    (t : Form π d n V U) : restrictForm π d n V le_rfl t = t := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  apply (test V (Line π d n U)).injective
  apply LinearMap.ext
  intro l
  have h : res (d.preimage_mono (le_refl U)) = 𝟙 Γ(Z, d ⁻¹ᵁ U) := Z.presheaf.map_id _
  rw [restrict_coord d n V v hU, h, ConcreteCategory.id_apply]
  exact (coord_spec d n V v hU t l).symm

theorem BasisSection.frame_independent (b : BasisSection δ π d σ deck n) (hU : IsAffineOpen U)
    (v w : DifferentialFrame π U) : b.form U hU v = b.form U hU w := by
  have e := b.agree U hU v U hU w U hU le_rfl le_rfl
  rwa [restrict_self hU v, restrict_self hU v] at e

theorem BasisSection.on_frame (b : BasisSection δ π d σ deck n) (F : DifferentialAtlas π)
    (v : DifferentialFrame π U) (hU : IsAffineOpen U) (l : Module.Dual ℂ V) :
    Matches (b.atlas F).component v l (coord d n V v hU (b.form U hU v) l) := by
  intro x S hS e f
  have h := b.agree (F.U x) (F.affine x) (F.frame x) U hU v S hS e f
  exact (restrict_coord d n V (F.frame x) (F.affine x) e _ l).symm.trans
    ((congrArg (fun t : Form π d n V S =>
        letI := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
        test V (Line π d n S) t l) h).trans (restrict_coord d n V v hU f _ l))

variable [CompactSpace X] [X.IsSeparated]

def Component.onBasis (c : Component δ π d σ deck F n) : BasisSection δ π d σ deck n where
  form _ hU v := (coord d n V v hU).symm (c.reCoeff v hU)
  equiv U hU v g := by
    apply (pull_iff σ deck n v hU _ g (δ g)).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact c.reCoeff_equiv v hU g
  agree U hU v W hW w S hS e f := by
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
    rw [← (test V (Line π d n S)).injective.eq_iff, LinearMap.ext_iff]
    intro l
    rw [restrict_coord d n V v hU, restrict_coord d n V w hW,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact matches_trans c (c.scalar_spec v hU l) (c.scalar_spec w hW l) hS e f

theorem BasisSection.recover (b : BasisSection δ π d σ deck n) (F : DifferentialAtlas π) :
    (b.atlas F).component.onBasis = b := by
  let c := (b.atlas F).component
  have eq : c.onBasis.form = b.form := by
    funext U hU v
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    apply (coord d n V v hU).injective
    change coord d n V v hU ((coord d n V v hU).symm (c.reCoeff v hU)) = _
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro l
    exact (c.on_frame v hU l).unique (c.scalar_spec v hU l) (b.on_frame F v hU l)
  exact BasisSection.ext eq

theorem Component.recover (c : Component δ π d σ deck F n) :
    (c.onBasis.atlas F).component = c := by
  apply Compatible.unique (c := c) _ (Compatible.refl c)
  intro x l
  change Matches c (F.frame x) l (coord d n V (F.frame x) (F.affine x)
    ((coord d n V (F.frame x) (F.affine x)).symm _) l)
  rw [LinearEquiv.apply_symm_apply]
  exact c.scalar_spec (F.frame x) (F.affine x) l

def basisEquiv (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    (F : DifferentialAtlas π) (n : ℕ) :
    BasisSection δ π d σ deck n ≃ Component δ π d σ deck F n where
  toFun b := (b.atlas F).component
  invFun c := c.onBasis
  left_inv b := b.recover F
  right_inv c := c.recover

end Liu1912.Cartan.Based.Hit
