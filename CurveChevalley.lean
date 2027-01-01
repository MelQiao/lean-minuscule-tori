module

public import CurveAdjoint

/-! Chevalley restriction is an explicit input, as in the equality
of affine quotients in Set-up 19.1(c)(i). The map on polynomial
rings is required to restrict along the actual Cartan inclusion.
Neither diagram equivariance nor weighted homogeneity is a field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Kostant
open PairGlue Module SymmetricAlgebra

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable {A : Type} [AddCommGroup A] [Module ℂ A]

def project (P : RootPairing R ℂ M N) (t : N →ₗ[ℂ] A) :
    Dual ℂ A →ₗ[ℂ] M :=
  P.toPerfPair.symm.toLinearMap.comp t.dualMap

theorem project_eval (t : N →ₗ[ℂ] A) (l : Dual ℂ A) (v : N) :
    P.toLinearMap (project P t l) v = l (t v) :=
  congrArg (fun m : Dual ℂ N => m v) (P.toPerfPair.apply_symm_apply (t.dualMap l))

def restrict (P : RootPairing R ℂ M N) (t : N →ₗ[ℂ] A) :
    Poly A →ₐ[ℂ] Functions M := lift ((ι ℂ _).comp (project P t))

theorem restrict_linear (t : N →ₗ[ℂ] A) (l : Dual ℂ A) :
    restrict P t (ι ℂ _ l) = ι ℂ _ (project P t l) :=
  lift_ι_apply _ _

theorem restrict_action (t : N →ₗ[ℂ] A) (g : A ≃ₗ[ℂ] A) (w : P.Aut)
    (ht : ∀ v, g (t v) = t (w.coweightEquiv v)) :
    (restrict P t).comp (pre g.toLinearMap) = (transport w).comp (restrict P t) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro l
  change restrict P t (pre g.toLinearMap (ι ℂ _ l)) = transport w (restrict P t (ι ℂ _ l))
  rw [pre_linear, restrict_linear, restrict_linear, transport_linear]
  apply congrArg (ι ℂ M)
  apply P.toPerfPair.injective
  apply LinearMap.ext
  intro v
  change P.toLinearMap _ v = P.toLinearMap _ v
  rw [project_eval, w.toLinearMap_weightEquiv, project_eval]
  exact congrArg l (ht v)

structure Chevalley (P : RootPairing R ℂ M N) (G : Subgroup (A ≃ₗ[ℂ] A)) (t : N →ₗ[ℂ] A) where
  incl : Function.Injective t
  iso : invariants G ≃ₐ[ℂ] weylRing P
  is_restriction : ∀ p : invariants G, (iso p).val = restrict P t p.val

variable {G : Subgroup (A ≃ₗ[ℂ] A)} {t : N →ₗ[ℂ] A} (C : Chevalley P G t)

def Chevalley.extend : weylRing P →ₐ[ℂ] Poly A :=
  (invariants G).val.comp C.iso.symm.toAlgHom

theorem Chevalley.restrict_extend (b : weylRing P) :
    restrict P t (C.extend b) = b.val := by
  change restrict P t (C.iso.symm b).val = _
  rw [← C.is_restriction, AlgEquiv.apply_symm_apply]

theorem Chevalley.invariant (g : A ≃ₗ[ℂ] A) (hg : g ∈ G) (b : weylRing P) :
    pre g.toLinearMap (C.extend b) = C.extend b :=
  (C.iso.symm b).property g hg

include C in
theorem Chevalley.determine {p q : Poly A} (hp : p ∈ invariants G) (hq : q ∈ invariants G)
    (e : restrict P t p = restrict P t q) : p = q := by
  have h : C.iso ⟨p, hp⟩ = C.iso ⟨q, hq⟩ := by
    apply Subtype.ext
    rw [C.is_restriction, C.is_restriction]
    exact e
  exact congrArg Subtype.val (C.iso.injective h)

theorem Chevalley.diagram (g : A ≃ₗ[ℂ] A) (w : P.Aut) (ht : ∀ v, g (t v) = t (w.coweightEquiv v))
    (hn : ∀ a ∈ G, ∃ k ∈ G, g.toLinearMap.comp a.toLinearMap = k.toLinearMap.comp g.toLinearMap)
    (b : weylRing P) : pre g.toLinearMap (C.extend b) = C.extend (onW w b) := by
  apply C.determine (stable _ hn (C.iso.symm b)) (C.iso.symm (onW w b)).property
  rw [← AlgHom.comp_apply, restrict_action _ _ _ ht, AlgHom.comp_apply,
    ← C.is_restriction, ← C.is_restriction, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rfl

theorem restrict_scale {n : ℕ} {p : Poly A} (z : ℂ) (h : Degree n (restrict P t p)) :
    restrict P t (pre (z • LinearMap.id) p) = z ^ n • restrict P t p := by
  let f : Functions M →ₐ[ℂ] Functions M := lift (z • ι ℂ M)
  have hf (v : M) : f (ι ℂ _ v) = z • ι ℂ _ v := lift_ι_apply _ _
  have k : (restrict P t).comp (pre (z • LinearMap.id)) = f.comp (restrict P t) := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro l
    change restrict P t (pre _ (ι ℂ _ l)) = f (restrict P t (ι ℂ _ l))
    rw [pre_linear, restrict_linear, restrict_linear, hf]
    have e : l.comp (z • LinearMap.id) = z • l := by
      ext x
      simp
    rw [e, map_smul, map_smul]
  rw [← AlgHom.comp_apply, k, AlgHom.comp_apply, Algebra.smul_def, map_pow]
  apply homogeneous_rescale f.toRingHom (RingHom.id (Functions M)) _ _ _ h
  · exact f.commutes
  · intro v
    exact (hf v).trans (Algebra.smul_def _ _)

theorem Chevalley.homogeneous (z : ℂ) {n : ℕ} (b : weylRing P) (hb : Degree n b.val) :
    pre (z • LinearMap.id) (C.extend b) = z ^ n • C.extend b := by
  apply C.determine (scale_stable z (C.iso.symm b))
    (Subalgebra.smul_mem (invariants G) (C.iso.symm b).property _)
  rw [map_smul]
  apply restrict_scale
  change Degree n (restrict P t (C.extend b))
  rwa [C.restrict_extend]

end Liu1912.Cartan.Based.Kostant
