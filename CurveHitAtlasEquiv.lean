module

public import CurveHitGlue

/-! Independence of the affine differential atlas for equivariant
forms of every degree. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme DifferentialAtlas

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X} {n : ℕ}
    {U W S T : X.Opens} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {δ : Δ →* (V ≃ₗ[ℂ] V)} {F G H : DifferentialAtlas π}

variable (c : Component δ π d σ deck F n) (v : DifferentialFrame π W)
    (hW : IsAffineOpen W)

theorem pull_res (e : S ≤ U) (g : Δ) (a : Γ(Z, d ⁻¹ᵁ U)) :
    res (d.preimage_mono e) (deckMap σ (stable_preimage σ d deck U) g a) =
      deckMap σ (stable_preimage σ d deck S) g (res (d.preimage_mono e) a) := by
  have h := PairGlue.Section.pull_res (d := d) (σ := σ) (deck := deck) e g
  exact congr($(h.symm).hom a)

def Compatible (b : Component δ π d σ deck G n) : Prop :=
  ∀ y l, Matches c (G.frame y) l (b.coeff y l)

theorem Compatible.symm {c : Component δ π d σ deck F n}
    {b : Component δ π d σ deck G n} (h : Compatible c b) : Compatible b c :=
  fun x l y S hS f e => (h y l x S hS e f).symm

variable [CompactSpace X] [X.IsSeparated]

def Component.scalar (l : Module.Dual ℂ V) : Γ(Z, d ⁻¹ᵁ W) :=
  (c.on_frame v hW l).exists.choose

theorem Component.scalar_spec (l : Module.Dual ℂ V) :
    Matches c v l (c.scalar v hW l) := (c.on_frame v hW l).exists.choose_spec

theorem Component.scalar_value (l : Module.Dual ℂ V) (x : ClosedPoint X)
    (e : S ≤ F.U x) (f : S ≤ W) (hS : IsAffineOpen S)
    (u : Γ(X, S)ˣ) (hu : DifferentialAtlas.read v f u.val =
      DifferentialAtlas.read (F.frame x) e 1) :
    res (d.preimage_mono f) (c.scalar v hW l) = (d.app S u.val) ^ n *
      res (d.preimage_mono e) (c.coeff x l) :=
  (write_iff d n _ _ e f hS u hu _ _).mp (c.scalar_spec v hW l x S hS e f)

set_option maxHeartbeats 900000 in
def Component.reCoeff : Coeff π d V W := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ W)).toAlgebra
  refine { toFun := c.scalar v hW, map_add' := ?_, map_smul' := ?_ }
  · intro l m
    apply aux_ext d F
    intro x
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    have hS := (F.affine x).inf hW
    obtain ⟨u, hu, -⟩ := ratio_on (F.frame x) v inf_le_left inf_le_right hS
    have h := fun q => c.scalar_value v hW q x inf_le_left inf_le_right hS u hu
    rw [map_add, h, h, h, map_add, map_add, mul_add]
  · intro z l
    apply aux_ext d F
    intro x
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ F.U x)).toAlgebra
    have hS := (F.affine x).inf hW
    obtain ⟨u, hu, -⟩ := ratio_on (F.frame x) v inf_le_left inf_le_right hS
    have h := fun q => c.scalar_value v hW q x inf_le_left inf_le_right hS u hu
    rw [RingHom.id_apply, h, map_smul, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, h, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      restrict_constants, restrict_constants, mul_left_comm]

theorem Component.reCoeff_equiv (g : Δ) (l : Module.Dual ℂ V) :
    deckMap σ (stable_preimage σ d deck W) g (c.reCoeff v hW l) =
      c.reCoeff v hW (l.comp (δ g).toLinearMap) := by
  apply (c.on_frame v hW (l.comp (δ g).toLinearMap)).unique _ (c.scalar_spec v hW _)
  intro x S hS e f
  rw [← c.equiv, pull_res (deck := deck) e g, pull_res (deck := deck) f g, ← deck_write π σ deck n g e,
    ← deck_write π σ deck n g f, c.scalar_spec v hW l x S hS e f]
  rfl

theorem matches_trans {b : Γ(Z, d ⁻¹ᵁ U)} {a : Γ(Z, d ⁻¹ᵁ W)}
    {v : DifferentialFrame π U} {w : DifferentialFrame π W} {l : Module.Dual ℂ V}
    (hb : Matches c v l b) (ha : Matches c w l a) (hS : IsAffineOpen S)
    (e : S ≤ U) (f : S ≤ W) :
    writeLine π d n e v (res (d.preimage_mono e) b) =
      writeLine π d n f w (res (d.preimage_mono f) a) := by
  apply write_ext d F _ _ _ _ hS
  intro x T hT k p
  rw [res_res, res_res]
  exact (hb x T hT k (p.trans e)).symm.trans (ha x T hT k (p.trans f))

def Component.reframe (G : DifferentialAtlas π) : Component δ π d σ deck G n where
  coeff y := c.reCoeff (G.frame y) (G.affine y)
  equiv y := c.reCoeff_equiv (G.frame y) (G.affine y)
  weight y z _ hS e f u hu l := (write_iff d n _ _ e f hS u hu _ _).mp
    (matches_trans c (c.scalar_spec (G.frame y) (G.affine y) l)
      (c.scalar_spec (G.frame z) (G.affine z) l) hS e f)

theorem Component.reframe_spec (G : DifferentialAtlas π) :
    Compatible c (c.reframe G) := fun y l => c.scalar_spec (G.frame y) (G.affine y) l

variable {c} {b : Component δ π d σ deck G n} {a : Component δ π d σ deck H n}

omit [CompactSpace X] [X.IsSeparated] in
theorem Compatible.refl (c : Component δ π d σ deck F n) : Compatible c c :=
  fun y l x S hS e f => c.agree l x y S hS e f

theorem Compatible.trans (h : Compatible c b) (k : Compatible b a) :
    Compatible c a := by
  intro z l x S hS e f
  exact matches_trans b (h.symm x l) (k z l) hS e f

theorem Compatible.unique {b' : Component δ π d σ deck G n} (h : Compatible c b)
    (h' : Compatible c b') : b = b' := by
  have eq : b.coeff = b'.coeff := by
    funext y
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ G.U y)).toAlgebra
    apply LinearMap.ext
    intro l
    exact (c.on_frame (G.frame y) (G.affine y) l).unique (h y l) (h' y l)
  cases b
  cases b'
  congr

theorem Component.reframe_self (c : Component δ π d σ deck F n) : c.reframe F = c :=
  (c.reframe_spec F).unique (Compatible.refl c)

theorem Component.reframe_trans (c : Component δ π d σ deck F n)
    (G H : DifferentialAtlas π) : (c.reframe G).reframe H = c.reframe H :=
  ((c.reframe_spec G).trans ((c.reframe G).reframe_spec H)).unique (c.reframe_spec H)

def atlasEquiv (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X)
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F G : DifferentialAtlas π)
    (n : ℕ) : Component δ π d σ deck F n ≃ Component δ π d σ deck G n where
  toFun c := c.reframe G
  invFun b := b.reframe F
  left_inv c := (c.reframe_trans G F).trans c.reframe_self
  right_inv b := (b.reframe_trans F G).trans b.reframe_self

def tensorAtlasEquiv [Module.Finite ℂ V] (δ : Δ →* (V ≃ₗ[ℂ] V))
    (π : X ⟶ Spec (.of ℂ)) (d : Z ⟶ X) (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ d = d) (F G : DifferentialAtlas π) (n : ℕ) :
    TensorSection δ π d σ deck F n ≃ TensorSection δ π d σ deck G n :=
  ((componentEquiv δ π d σ deck F n).trans (atlasEquiv δ π d σ deck F G n)).trans
    (componentEquiv δ π d σ deck G n).symm

theorem tensorAtlasEquiv_spec [Module.Finite ℂ V] (G : DifferentialAtlas π)
    (t : TensorSection δ π d σ deck F n) (x y : ClosedPoint X)
    (S : X.Opens) (hS : IsAffineOpen S) (e : S ≤ F.U x) (f : S ≤ G.U y) :
    restrictForm π d n V e (t.form x) =
      restrictForm π d n V f ((tensorAtlasEquiv δ π d σ deck F G n t).form y) := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ S)).toAlgebra
  rw [← (test V (Line π d n S)).injective.eq_iff, LinearMap.ext_iff]
  intro l
  rw [restrict_coord d n V (F.frame x) (F.affine x),
    restrict_coord d n V (G.frame y) (G.affine y)]
  change _ = writeLine π d n f (G.frame y) (res (d.preimage_mono f)
    (coord d n V (G.frame y) (G.affine y)
      ((coord d n V (G.frame y) (G.affine y)).symm
        ((t.component.reframe G).coeff y)) l))
  rw [LinearEquiv.apply_symm_apply]
  exact t.component.reframe_spec G y l x S hS e f

end Liu1912.Cartan.Based.Hit
