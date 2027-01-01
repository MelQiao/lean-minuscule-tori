module

public import CurveSource

/-! Transport under simultaneous change of the lift and the weight,
as in Liu v3, p. 384, (19.11). We compare the actual functions first. -/

@[expose] public section
noncomputable section
namespace Liu1912.FormalMap
open AdicCompletion

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  {p : Ideal A} {q : Ideal B} {r : Ideal D}

theorem compose (f : A →+* B) (g : B →+* D) (l : A →+* D)
    (hf : p ≤ q.comap f) (hg : q ≤ r.comap g) (hl : p ≤ r.comap l)
    (e : ∀ a, g (f a) = l a) :
    (pull g hg).comp (pull f hf) = pull l hl := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective p A a
  apply ext_evalₐ
  intro n
  rw [RingHom.comp_apply, pull_eval, pull_eval, pull_eval, evalₐ_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, e]

theorem undo (f : A →+* B) (g : B →+* A)
    (hf : p ≤ q.comap f) (hg : q ≤ p.comap g) (e : ∀ a, g (f a) = a) :
    (pull g hg).comp (pull f hf) = RingHom.id (AdicCompletion p A) := by
  rw [compose f g (RingHom.id A) hf hg (show p ≤ p.comap (RingHom.id A) from le_rfl) e]
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective p A a
  apply ext_evalₐ
  intro n
  rw [RingHom.id_apply, pull_eval, evalₐ_mk, Ideal.quotientMap_mk, RingHom.id_apply]

end Liu1912.FormalMap

namespace Liu1912.Curve
open Quadratic
open scoped Pointwise

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  (p : Ideal A) (c : p.primesOver B) (G : Type) [Group G] [MulSemiringAction G B]
  [SMulCommClass G A B] (g : G)

theorem inverse_le :
    (g • c).val ≤ c.val.comap (MulSemiringAction.toRingHom G B g⁻¹) := by
  intro x hx
  exact (Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := g)).mp hx

def transportEquiv : AdicCompletion c.val B ≃+* AdicCompletion (g • c).val B :=
  RingEquiv.ofRingHom (transport p c G g)
    (FormalMap.pull (MulSemiringAction.toRingHom G B g⁻¹) (inverse_le p c G g))
    (FormalMap.undo _ _ _ _ (smul_inv_smul g))
    (FormalMap.undo _ _ _ _ (inv_smul_smul g))

def moveChart (dc : AdicCompletion c.val B ≃+* O) : AdicCompletion (g • c).val B ≃+* O :=
  (transportEquiv p c G g).symm.trans dc

theorem moveChart_apply (dc : AdicCompletion c.val B ≃+* O) (a : AdicCompletion c.val B) :
    moveChart p c G g dc (transport p c G g a) = dc a :=
  congrArg dc ((transportEquiv p c G g).symm_apply_apply a)

theorem moveChart_complex [Algebra ℂ A] [Algebra ℂ B] [IsScalarTower ℂ A B]
    (dc : AdicCompletion c.val B ≃+* O) (hdc : ComplexChart c.val dc) :
    ComplexChart (g • c).val (moveChart p c G g dc) := by
  intro z
  have e : g • algebraMap ℂ B z = algebraMap ℂ B z := by
    rw [IsScalarTower.algebraMap_apply ℂ A B, Algebra.algebraMap_eq_smul_one,
      smul_comm g, smul_one]
  rw [← e, ← transport_apply, moveChart_apply, hdc]

theorem moveChart_pull (dc : AdicCompletion c.val B ≃+* O) (a : AdicCompletion p A) :
    moveChart p c G g dc (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) =
      dc (FormalMap.pull (algebraMap A B) (under_le p c) a) := by
  have e : (transport p c G g).comp (FormalMap.pull (algebraMap A B) (under_le p c)) =
      FormalMap.pull (algebraMap A B) (under_le p (g • c)) := by
    apply FormalMap.compose
    intro x
    change g • algebraMap A B x = _
    simp [Algebra.algebraMap_eq_smul_one, smul_comm g]
  rw [← e, RingHom.comp_apply, moveChart_apply]

end Liu1912.Curve

namespace Liu1912.Fibre.Affine
open Curve Quadratic
open scoped Pointwise

variable (G : Type) [Group G] {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B]
  {n : ℕ} [MulAction G (Fin n)]
  (p : Ideal A) (c : p.primesOver B) (dc : discAt c ≃+* O) (g : G)

local notation "D" => (invariant G A B (Fin n))
local notation "Y" => p.primesOver D

theorem image_move (j : Fin n) :
    image G p (c, j) = image G p (g • c, g • j) := by
  apply Subtype.ext
  apply Ideal.ext
  intro f
  change projection G j f ∈ c.val ↔ projection G (g • j) f ∈ g • c.val
  rw [projection_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

theorem along_image (j : Fin n) (y : Y) (h : y = image G p (c, j)) (a : ∀ y : Y, discAt y) :
    onFormalFibre G p c dc j a =
      (dc (FormalMap.pull (projection G j).toRingHom (p := y.val) (q := c.val)
        (by subst y; exact le_rfl) (a y)) : L) := by
  subst y
  rfl

theorem formal_move (j : Fin n) (a : ∀ y : Y, discAt y) :
    onFormalFibre G p (g • c) (moveChart p c G g dc) (g • j) a =
      onFormalFibre G p c dc j a := by
  let y := image G p (c, j)
  have h : y = image G p (g • c, g • j) := image_move G p c g j
  have le : y.val ≤ (g • c).val.comap (projection G (g • j)).toRingHom := by
    rw [h]
    exact le_rfl
  have e : (Curve.transport p c G g).comp
      (FormalMap.pull (projection G j).toRingHom (p := y.val) (q := c.val) le_rfl) =
        FormalMap.pull (projection G (g • j)).toRingHom le := by
    apply FormalMap.compose
    intro x
    exact (projection_smul G g j x).symm
  rw [along_image G p (g • c) _ (g • j) y h, ← e, RingHom.comp_apply, moveChart_apply]
  rfl

theorem moved_choices (d : AdicCompletion p A ≃+* O) (e : discAt (g • c) ≃+* O)
    (hc : ∀ a, dc (FormalMap.pull (algebraMap A B) (under_le p c) a) = discBaseChange (d a))
    (he : ∀ a, e (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) = discBaseChange (d a)) :
    e = moveChart p c G g dc ∨ e = (moveChart p c G g dc).trans discTwist := by
  apply chart_choices ((FormalMap.pull (algebraMap A B) (under_le p (g • c))).comp d.symm.toRingHom)
  · intro a
    rw [RingHom.comp_apply, moveChart_pull, hc, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  · intro a
    rw [RingHom.comp_apply, he, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]

theorem ordinary_moved_chart (d : AdicCompletion p A ≃+* O) (e : discAt (g • c) ≃+* O)
    (hc : ∀ a, dc (FormalMap.pull (algebraMap A B) (under_le p c) a) = d a)
    (he : ∀ a, e (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) = d a) :
    e = moveChart p c G g dc := by
  apply RingEquiv.ext
  intro x
  let a := d.symm (e x)
  have eq : FormalMap.pull (algebraMap A B) (under_le p (g • c)) a = x :=
    e.injective ((he a).trans (d.apply_symm_apply _))
  rw [← eq, moveChart_pull, he, hc]

/-- A single sign applies to all the weights and all functions at once. -/
theorem formal_move_choices (d : AdicCompletion p A ≃+* O) (e : discAt (g • c) ≃+* O)
    (hc : ∀ a, dc (FormalMap.pull (algebraMap A B) (under_le p c) a) = discBaseChange (d a))
    (he : ∀ a, e (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) = discBaseChange (d a)) :
    (∀ (j : Fin n) a, onFormalFibre G p (g • c) e (g • j) a = onFormalFibre G p c dc j a) ∨
    (∀ (j : Fin n) a, onFormalFibre G p (g • c) e (g • j) a = twist (onFormalFibre G p c dc j a)) := by
  rcases moved_choices G p c dc g d e hc he with h | h
  · rw [h]
    exact Or.inl (formal_move G p c dc g)
  · right
    intro j a
    rw [h, ← formal_move G p c dc g j a]
    exact coe_discTwist _

open TensorProduct

theorem compare_generic {F : Type} [Field F] [Algebra A F] [Algebra F L]
    (j : Fin n) (φ ψ : (F ⊗[A] D) →ₐ[F] L)
    (hφ : ∀ x, φ (1 ⊗ₜ[A] x) = CompletedOrder.affine c.val dc (projection G j x))
    (hψ : ∀ x, ψ (1 ⊗ₜ[A] x) =
      CompletedOrder.affine (g • c).val (moveChart p c G g dc) (projection G (g • j) x)) :
    ψ = φ := by
  apply AlgHom.ext
  intro r
  induction r using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh]
  | tmul t x =>
    have eq : t ⊗ₜ[A] x = t • ((1 : F) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [eq, map_smul, map_smul, hψ, hφ, projection_smul]
    congr 1
    exact congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (by
      change moveChart p c G g dc (algebraMap B _ (g • projection G j x)) =
        dc (algebraMap B _ (projection G j x))
      rw [← transport_apply, moveChart_apply])

/-- Two arbitrary compatible choices over a fixed base chart give a single
common change of sign on the entire punctured fibre, including poles. -/
theorem generic_move_choices [Algebra A K]
    (d : AdicCompletion p A ≃+* O) (e : discAt (g • c) ≃+* O)
    (hc : ∀ a, dc (FormalMap.pull (algebraMap A B) (under_le p c) a) = discBaseChange (d a))
    (he : ∀ a, e (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) = discBaseChange (d a))
    (φ ψ : Fin n → (K ⊗[A] D) →ₐ[K] L)
    (hφ : ∀ j x, φ j (1 ⊗ₜ[A] x) = CompletedOrder.affine c.val dc (projection G j x))
    (hψ : ∀ j x, ψ j (1 ⊗ₜ[A] x) = CompletedOrder.affine (g • c).val e (projection G j x)) :
    (∀ j, ψ (g • j) = φ j) ∨ (∀ j, ψ (g • j) = involution.toAlgHom.comp (φ j)) := by
  rcases moved_choices G p c dc g d e hc he with h | h
  · subst e
    exact Or.inl fun j => compare_generic G p c dc g j _ _ (hφ j) (hψ (g • j))
  · subst e
    right
    intro j
    have eq : involution.toAlgHom.comp (ψ (g • j)) = φ j := by
      apply compare_generic G p c dc g j _ _ (hφ j)
      intro x
      rw [AlgHom.comp_apply, hψ]
      change twist (discTwist _ : L) = _
      rw [coe_discTwist, twist_twice]
      rfl
    apply AlgHom.ext
    intro x
    exact (twist_twice _).symm.trans (congrArg twist (DFunLike.congr_fun eq x))

theorem generic_move_order [Algebra A K]
    (d : AdicCompletion p A ≃+* O) (e : discAt (g • c) ≃+* O)
    (hc : ∀ a, dc (FormalMap.pull (algebraMap A B) (under_le p c) a) = discBaseChange (d a))
    (he : ∀ a, e (FormalMap.pull (algebraMap A B) (under_le p (g • c)) a) = discBaseChange (d a))
    (φ ψ : Fin n → (K ⊗[A] D) →ₐ[K] L)
    (hφ : ∀ j x, φ j (1 ⊗ₜ[A] x) = CompletedOrder.affine c.val dc (projection G j x))
    (hψ : ∀ j x, ψ j (1 ⊗ₜ[A] x) = CompletedOrder.affine (g • c).val e (projection G j x))
    (j : Fin n) (a : (K ⊗[A] D)ˣ) :
    (ψ (g • j) a.val).order = (φ j a.val).order := by
  rcases generic_move_choices G p c dc g d e hc he φ ψ hφ hψ with E | E
  · rw [E]
  · rw [E]
    exact order_twist (a.isUnit.map (φ j)).ne_zero

end Liu1912.Fibre.Affine
