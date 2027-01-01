module

public import CurveHitTwist

/-! The associated coefficient module is a sheaf of equivariant functions.
Gluing uses the structure sheaf of the entire diagram cover. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TopologicalSpace TensorProduct DifferentialAtlas

variable {X Z : Scheme.{0}} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    (δ : Δ →* (V ≃ₗ[ℂ] V)) (π : X ⟶ Spec (.of ℂ)) {d : Z ⟶ X}
    (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ d = d)
    {U S T : X.Opens}

def associatedTensorEquiv [Module.Finite ℂ V] (U : X.Opens) :
    letI := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
    associated δ π σ deck U ≃ {t : V ⊗[ℂ] Γ(Z, d ⁻¹ᵁ U) // ∀ g,
      (deckAlg π σ deck U g).toLinearMap.lTensor V t =
        (δ g).toLinearMap.rTensor Γ(Z, d ⁻¹ᵁ U) t} := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  symm
  exact Equiv.subtypeEquiv (test V Γ(Z, d ⁻¹ᵁ U)).toEquiv
    (fun t => forall_congr' fun g =>
      equivariance_iff (δ g).toLinearMap (deckAlg π σ deck U g).toLinearMap t)

theorem restrictAssociated_val (e : S ≤ U) (x : associated δ π σ deck U) (l : Module.Dual ℂ V) :
    (restrictAssociated δ π σ deck e x).val l = res (d.preimage_mono e) (x.val l) := rfl

theorem restrictAssociated_self (x : associated δ π σ deck U) :
    restrictAssociated δ π σ deck le_rfl x = x := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  have h : res (d.preimage_mono (le_refl U)) = 𝟙 Γ(Z, d ⁻¹ᵁ U) := Z.presheaf.map_id _
  apply Subtype.ext
  apply LinearMap.ext
  intro l
  rw [restrictAssociated_val, h, ConcreteCategory.id_apply]

theorem restrictAssociated_comp (e : S ≤ U) (f : T ≤ S) (x : associated δ π σ deck U) :
    restrictAssociated δ π σ deck f (restrictAssociated δ π σ deck e x) =
      restrictAssociated δ π σ deck (f.trans e) x := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ T)).toAlgebra
  apply Subtype.ext
  apply LinearMap.ext
  intro l
  rw [restrictAssociated_val, restrictAssociated_val, restrictAssociated_val, res_res]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem associated_glue {I : Type} (W : I → X.Opens) (le : ∀ i, W i ≤ U) (cov : U ≤ ⨆ i, W i)
    (x : ∀ i, associated δ π σ deck (W i))
    (agree : ∀ i j, restrictAssociated δ π σ deck (inf_le_left (b := W j)) (x i) =
      restrictAssociated δ π σ deck inf_le_right (x j)) :
    ∃! y : associated δ π σ deck U, ∀ i, restrictAssociated δ π σ deck (le i) y = x i := by
  let _ := (constants (d ≫ π) (d ⁻¹ᵁ U)).toAlgebra
  have cover : d ⁻¹ᵁ U ≤ ⨆ i, d ⁻¹ᵁ W i := by
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cov (show d z ∈ U from hz))
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have local_eq {a b : Γ(Z, d ⁻¹ᵁ U)}
      (h : ∀ i, res (d.preimage_mono (le i)) a = res (d.preimage_mono (le i)) b) : a = b :=
    Z.sheaf.eq_of_locally_eq' (fun i => d ⁻¹ᵁ W i) (d ⁻¹ᵁ U)
      (fun i => homOfLE (d.preimage_mono (le i))) cover a b h
  have aux (l : Module.Dual ℂ V) : ∃ a : Γ(Z, d ⁻¹ᵁ U),
      ∀ i, res (d.preimage_mono (le i)) a = (x i).val l := by
    have comp : TopCat.Presheaf.IsCompatible Z.presheaf (fun i => d ⁻¹ᵁ W i)
        (fun i => (x i).val l) := by
      intro i j
      exact congrArg (fun q : associated δ π σ deck (W i ⊓ W j) => q.val l) (agree i j)
    exact (Z.sheaf.existsUnique_gluing' (fun i => d ⁻¹ᵁ W i) (d ⁻¹ᵁ U)
      (fun i => homOfLE (d.preimage_mono (le i))) cover (fun i => (x i).val l) comp).exists
  choose a ha using aux
  let b : Coeff π d V U := {
    toFun := a
    map_add' := by
      intro l k
      apply local_eq
      intro i
      let _ := (constants (d ≫ π) (d ⁻¹ᵁ W i)).toAlgebra
      rw [map_add, ha, ha, ha, map_add]
    map_smul' := by
      intro z l
      apply local_eq
      intro i
      let _ := (constants (d ≫ π) (d ⁻¹ᵁ W i)).toAlgebra
      change res _ (a (z • l)) = restrictAlg π d (le i) (z • a l)
      rw [map_smul, ha, map_smul]
      exact congrArg (z • ·) (ha l i) |>.symm }
  have hb : b ∈ associated δ π σ deck U := by
    intro g l
    apply local_eq
    intro i
    change res _ (deckMap σ _ g (a l)) = res _ (a _)
    rw [pull_res (deck := deck) (le i) g, ha, ha]
    exact (x i).property g l
  refine ⟨⟨b, hb⟩, ?_, ?_⟩
  · intro i
    let _ := (constants (d ≫ π) (d ⁻¹ᵁ W i)).toAlgebra
    exact Subtype.ext (LinearMap.ext fun l => ha l i)
  · intro y hy
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    apply local_eq
    intro i
    exact (congrArg (fun q : associated δ π σ deck (W i) => q.val l) (hy i)).trans (ha l i).symm

end Liu1912.Cartan.Based.Hit
