module

public import CurveMinAction

/-! The adjoint root datum has character lattice the root lattice Q.
Its cocharacters form Hom(Q, ℤ). The minuscule points here are defined
over ℤ before comparison with the complex Cartan vector space. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin
open Function

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

abbrev Lattice := Module.Dual ℤ (P.rootSpan ℤ)

def Integral := {f : Lattice P // f ≠ 0 ∧
  ∀ a, f (P.rootSpanMem ℤ a) ∈ ({-1, 0, 1} : Set ℤ)}

variable {P}

theorem roots_ext (B : P.Base) {f g : Lattice P}
    (h : ∀ a, f (P.rootSpanMem ℤ a) = g (P.rootSpanMem ℤ a)) : f = g := by
  apply B.toWeightBasisInt.ext
  intro i
  have e : B.toWeightBasisInt i = P.rootSpanMem ℤ i.val :=
    Subtype.ext (B.coe_toWeightBasisInt_apply i)
  rw [e, h]

variable [P.IsRootSystem] (B : P.Base)

def realize : Lattice P →ₗ[ℤ] N where
  toFun f := P.flip.toPerfPair.symm
    (B.toWeightBasis.constr ℂ fun i => (f (P.rootSpanMem ℤ i.val) : ℂ))
  map_add' f g := by
    rw [← map_add]
    apply congrArg
    apply B.toWeightBasis.ext
    intro i
    simp only [Module.Basis.constr_basis, LinearMap.add_apply, Int.cast_add]
  map_smul' k f := by
    rw [RingHom.id_apply, ← map_zsmul]
    apply congrArg
    apply B.toWeightBasis.ext
    intro i
    simp only [Module.Basis.constr_basis, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id]

theorem realize_simple (f : Lattice P) (i : B.support) :
    P.root' i.val (realize B f) = (f (P.rootSpanMem ℤ i.val) : ℂ) := by
  change P.flip.toPerfPair (P.flip.toPerfPair.symm
    (B.toWeightBasis.constr ℂ fun j => (f (P.rootSpanMem ℤ j.val) : ℂ))) (P.root i.val) = _
  rw [LinearEquiv.apply_symm_apply, ← B.toWeightBasis_apply, Module.Basis.constr_basis]

theorem realize_eval (f : Lattice P) (x : P.rootSpan ℤ) :
    P.flip.toPerfPair (realize B f) x.val = (f x : ℂ) := by
  let l := ((P.flip.toPerfPair (realize B f)).restrictScalars ℤ).comp (P.rootSpan ℤ).subtype
  let r := (Algebra.linearMap ℤ ℂ).comp f
  have eq : l = r := by
    apply B.toWeightBasisInt.ext
    intro i
    have e : B.toWeightBasisInt i = P.rootSpanMem ℤ i.val :=
      Subtype.ext (B.coe_toWeightBasisInt_apply i)
    rw [e]
    exact realize_simple B f i
  exact DFunLike.congr_fun eq x

theorem realize_root (f : Lattice P) (a : R) :
    P.root' a (realize B f) = (f (P.rootSpanMem ℤ a) : ℂ) :=
  realize_eval B f (P.rootSpanMem ℤ a)

theorem realize_injective : Injective (realize B) := by
  intro f g e
  apply roots_ext B
  intro a
  apply Int.cast_injective (α := ℂ)
  rw [← realize_root, ← realize_root, e]

include B in
theorem vector_ext {x y : N} (h : ∀ a, P.root' a x = P.root' a y) : x = y := by
  apply P.flip.toPerfPair.injective
  apply B.toWeightBasis.ext
  intro i
  rw [B.toWeightBasis_apply]
  exact h _

theorem realize_range (y : N) :
    y ∈ LinearMap.range (realize B) ↔ ∀ a, ∃ z : ℤ, P.root' a y = (z : ℂ) := by
  constructor
  · rintro ⟨f, rfl⟩ a
    exact ⟨_, realize_root B f a⟩
  intro h
  choose v hv using h
  let f : Lattice P := B.toWeightBasisInt.constr ℤ fun i => v i.val
  refine ⟨f, P.flip.toPerfPair.injective (B.toWeightBasis.ext ?_)⟩
  intro i
  have e : P.rootSpanMem ℤ i.val = B.toWeightBasisInt i :=
    Subtype.ext (B.coe_toWeightBasisInt_apply i).symm
  rw [B.toWeightBasis_apply]
  change P.root' i.val (realize B f) = P.root' i.val y
  rw [realize_simple, hv, e]
  simp only [f, Module.Basis.constr_basis]

def includeIntegral (f : Integral P) : Xmin P :=
  ⟨realize B f.val, by
    refine ⟨(map_ne_zero_iff _ (realize_injective B)).mpr f.property.1, fun a => ?_⟩
    rw [realize_root]
    have h := f.property.2 a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact_mod_cast h⟩

theorem include_bijective : Bijective (includeIntegral B) := by
  constructor
  · intro f g e
    exact Subtype.ext (realize_injective B (congrArg Subtype.val e))
  intro y
  obtain ⟨f, hf⟩ := (realize_range B y.val).mpr (by
    intro a
    have h := y.property.2 a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact ⟨-1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩)
  refine ⟨⟨f, ?_, ?_⟩, Subtype.ext hf⟩
  · exact fun h => y.property.1 (by rw [← hf, h, map_zero])
  · intro a
    have h := y.property.2 a
    rw [← hf, realize_root] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact_mod_cast h

def integralEquiv : Integral P ≃ Xmin P :=
  Equiv.ofBijective (includeIntegral B) (include_bijective B)

variable [P.IsCrystallographic]

theorem realize_coroot (a : R) : realize B (P.coroot'In ℤ a) = P.coroot a := by
  apply vector_ext B
  intro b
  rw [realize_root, RootPairing.coroot'In_rootSpanMem_eq_pairingIn,
    RootPairing.root'_coroot_eq_pairing]
  exact P.algebraMap_pairingIn ℤ _ _

theorem realize_coroot_lattice :
    Submodule.map (realize B) (Submodule.span ℤ (Set.range (P.coroot'In ℤ))) =
      P.corootSpan ℤ := by
  rw [Submodule.map_span, ← Set.range_comp,
    show realize B ∘ P.coroot'In ℤ = P.coroot from funext (realize_coroot B)]

end Liu1912.Cartan.Based.Xmin
