module

public import CurveCanonicalForms

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem homogeneous_rescale {B : Type} [CommRing B] (f g : Functions M →+* B) (u : B)
    (c : ∀ z : ℂ, f (algebraMap ℂ (Functions M) z) = g (algebraMap ℂ (Functions M) z))
    (h : ∀ v : M, f (SymmetricAlgebra.ι ℂ M v) = u * g (SymmetricAlgebra.ι ℂ M v))
    {n : ℕ} {b : Functions M} (hb : b ∈ (SymmetricAlgebra.ι ℂ M).range ^ n) :
    f b = u ^ n * g b := by
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap z => rw [c, pow_zero, one_mul]
  | add _ _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, map_add, mul_add]
  | mem_mul _ hm i x _ ih =>
    obtain ⟨y, rfl⟩ := hm
    rw [map_mul, map_mul, h, ih, pow_succ']
    ac_rfl

variable {R N : Type} [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} [Fintype R] [Module.Finite ℂ M]
    {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {x y : X} (F : Pair η π base E x) (J : Pair η π base E y)

omit [Module.Finite ℂ M] in
theorem weylDisc_homogeneous :
    (weylDisc P).val ∈ (SymmetricAlgebra.ι ℂ M).range ^ Fintype.card R := by
  classical
  suffices ∀ s : Finset R,
      ∏ i ∈ s, linearRoot P i ∈ (SymmetricAlgebra.ι ℂ M).range ^ s.card by
    have h := this Finset.univ
    rw [Finset.card_univ] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (show linearRoot P i ∈ (SymmetricAlgebra.ι ℂ M).range from
      ⟨P.root i, rfl⟩) ih

def Pair.res {S : X.Opens} (e : S ≤ F.U) : Functions M →+* Γ(V, q ⁻¹ᵁ S) :=
  (V.presheaf.map (homOfLE (q.preimage_mono e)).op).hom.comp (sectionMap P π q F.U F.t)

theorem Pair.res_constant {S : X.Opens} (e : S ≤ F.U) (a : ℂ) :
    F.res e (algebraMap ℂ (Functions M) a) = constants (q ≫ π) (q ⁻¹ᵁ S) a := by
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ F.U)).toAlgebra
  rw [Pair.res, RingHom.comp_apply, show sectionMap P π q F.U F.t (algebraMap ℂ (Functions M) a) =
    constants (q ≫ π) (q ⁻¹ᵁ F.U) a from (cartanPoint P _ F.t).commutes a]
  rw [constants, constants, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc,
    Scheme.Hom.appLE_map]

theorem Pair.res_over {S : X.Opens} (e : S ≤ F.U) (b : weylRing P) :
    E.pull S (Z.presheaf.map (homOfLE (d₀.preimage_mono e)).op (F.h b)) = F.res e b.val := by
  rw [Pair.res, RingHom.comp_apply, F.over, Auxiliary.pull, Auxiliary.pull]
  change E.map.appLE _ _ _ (Z.presheaf.map _ _) =
    V.presheaf.map _ (E.map.appLE _ _ _ _)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

variable [AlgebraicGeometry.IsIntegral Z] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V]

set_option maxHeartbeats 1200000 in
theorem Pair.weighted_change [X.IsSeparated]
    (a : DifferentialFrame π F.U) (b : DifferentialFrame π J.U) (h : F.same_form J a b) :
    let S := F.U ⊓ J.U
    letI := (constants π S).toAlgebra
    ∃ u : Γ(X, S)ˣ,
      KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_right).op b.z) =
        u.val • KaehlerDifferential.D ℂ Γ(X, S) (X.presheaf.map (homOfLE inf_le_left).op a.z) ∧
      ∀ (n : ℕ) (w : weylRing P), w.val ∈ (SymmetricAlgebra.ι ℂ M).range ^ n →
        Z.presheaf.map (homOfLE (d₀.preimage_mono inf_le_left)).op (F.h w) =
          d₀.app S u.val ^ n *
          Z.presheaf.map (homOfLE (d₀.preimage_mono inf_le_right)).op (J.h w) := by
  let _ := (constants π (F.U ⊓ J.U)).toAlgebra
  let _ := (overlapPull q F.U J.U).toAlgebra
  obtain ⟨e, he⟩ := a.basis _ inf_le_left (F.affine.inf J.affine)
  obtain ⟨e', he'⟩ := b.basis _ inf_le_right (F.affine.inf J.affine)
  unfold same_form at h
  dsimp only at h
  rw [← he, ← he'] at h
  obtain ⟨u, eu, hu⟩ := tensor_transition e e' _ _ h
  refine ⟨u, ?_, fun n w hw => ?_⟩
  · dsimp only
    rw [← he, ← he', ← eu, ← map_smul, smul_eq_mul, mul_one]
  · apply E.pull_injective (F.U ⊓ J.U)
    rw [map_mul, map_pow, E.pull_over, F.res_over inf_le_left, J.res_over inf_le_right]
    refine homogeneous_rescale _ _ _ ?_ ?_ hw
    · intro z
      rw [F.res_constant, J.res_constant]
    · intro v
      rw [Pair.res, Pair.res, RingHom.comp_apply, RingHom.comp_apply, section_linear, section_linear]
      exact hu v

end Liu1912.Cartan.Based
