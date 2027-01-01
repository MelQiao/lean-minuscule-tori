module

public import ArrowLaw
public import TargetCentralizer

/-! Uniqueness of the morphism specified by the lattice map.
Evaluate at the universal point of the source, rather than only on
rational points of the base field. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveWeilBase WithConv Coalgebra
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

attribute [local instance 80] groupOver

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [HopfAlgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  (μ : A →ₐ[F] S)

section
variable (D : Type) [CommRing D] [Algebra F D]

def onUnits (law : GroupLaw W μ) :
    (E ⊗[F] D)ˣ →* GroupAt F A D := by
  let c := Equiv.ofBijective _ (W.represents D)
  exact MonoidHom.mk' (fun z => toConv ((c.symm z).comp μ)) fun x y =>
    law _ _ _ ((c.apply_symm_apply (x * y)).trans
      (congrArg₂ (· * ·) (c.apply_symm_apply x) (c.apply_symm_apply y)).symm)

theorem onUnits_point (law : GroupLaw W μ) (p : S →ₐ[F] D) :
    onUnits W μ D law (push F p W.universal) = toConv (p.comp μ) := by
  let c := Equiv.ofBijective _ (W.represents D)
  exact congrArg (fun q => toConv (q.comp μ)) (c.symm_apply_apply p)

end

variable [IsCocomm F A] {n : ℕ} (u : Fin n → E →ₐ[F] H) (f : Fin n → M →+ ℤ)

theorem recover_product (split : Function.Bijective (sheets u))
    (given : Defines W e u f μ) : Over W e u f μ := by
  let D := H ⊗[F] S
  obtain ⟨law, axes⟩ := given
  choose δ basis sends using axes
  let z (i) := sheetUnit W (u i)
  let r (i) := (evaluateUnit H (z i)).comp (δ i)
  let p (i) := (AlgHom.liftEquiv F H S D).symm (r i)
  let t (i) := push F (p i) W.universal
  let k : S →ₐ[F] D := Algebra.TensorProduct.includeRight
  have hi (i j) : project (u j) (t i) = if j = i then z i else 1 := by
    change project (u j) (push F ((AlgHom.liftEquiv F H S D).symm (r i)) W.universal) = _
    rw [project_sheet]
    apply Units.ext
    change evaluateUnit H (z i) (δ i (sheet W (u j))) = _
    rw [basis, evaluate_axis]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, zpow_one]
    · rw [ite_eq_right hj, ite_eq_right hj, zpow_zero]
  have hu : push F k W.universal = ∏ i, t i := by
    apply (project_bijective (D := D) u split).injective
    funext j
    have he := project_sheet W u (AlgHom.id H D) j
    change project (u j) (push F k W.universal) =
      Units.map (AlgHom.id H D).toRingHom.toMonoidHom (sheetUnit W (u j)) at he
    change project (u j) (push F k W.universal) = project (u j) (∏ i, t i)
    rw [he, map_prod, Finset.prod_eq_single j]
    · rw [hi, ite_eq_left rfl]; rfl
    · intro i _ hij
      rw [hi, ite_eq_right (Ne.symm hij)]
    · simp
  have ht (i) : onUnits W μ D law (t i) = onePoint e (f i) (z i) := by
    dsimp only [t]
    rw [onUnits_point]
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    change evaluateUnit H (z i) (δ i (1 ⊗ₜ[F] μ a)) = _
    rw [sends, onePoint_apply]
  have hall : toConv (k.comp μ) = upstairs W e u f := by
    rw [← onUnits_point W μ D law, hu, map_prod, upstairs]
    exact Finset.prod_congr rfl fun i _ => ht i
  exact fun a => congrArg (fun t => t.ofConv a) hall

theorem has_specification (split : Function.Bijective (sheets u))
    (hμ : Over W e u f μ) : Defines W e u f μ := by
  refine ⟨group_law W e u f μ hμ, fun i => ?_⟩
  obtain ⟨δ, hδ⟩ := axes_exist W u split i
  exact ⟨δ, hδ, image_axis W e u f μ hμ i δ hδ⟩

theorem unique_from_lattice (split : Function.Bijective (sheets u))
    (prod : ∃! ν, Over W e u f ν) : ∃! ν, Defines W e u f ν := by
  obtain ⟨ν, hν, uniq⟩ := prod
  exact ⟨ν, has_specification W e _ u f split hν, fun α h =>
    uniq α (recover_product W e α u f split h)⟩

end Liu1912.Arrow
