module

public import CurveWeilUniversal

/-! Local Weil models and the comparison preserving the universal unit. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveWeil
open Quadratic TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring

variable {E D R S : Type} [CommRing E] [Algebra K E]
  [CommRing D] [Algebra K D] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

abbrev change (E : Type) [CommRing E] [Algebra K E] (f : R →ₐ[K] S) :
    E ⊗[K] R →ₐ[K] E ⊗[K] S :=
  Algebra.TensorProduct.map (AlgHom.id K E) f

abbrev push (f : R →ₐ[K] S) : (E ⊗[K] R)ˣ →* (E ⊗[K] S)ˣ :=
  Units.map (change E f).toRingHom.toMonoidHom

theorem change_comp (f : R →ₐ[K] S) (g : S →ₐ[K] D) (z : E ⊗[K] R) :
    change E (g.comp f) z = change E g (change E f z) := by
  rw [change, Algebra.TensorProduct.map_id_comp]
  rfl

/-- For any finite-dimensional commutative algebra, including nonreduced
algebras, the functor of units after scalar extension is representable. -/
theorem exists_weil (E : Type) [CommRing E] [Algebra K E] [Module.Finite K E] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R), Nonempty (Weil R E) := by
  obtain ⟨R, _, _, ⟨W⟩⟩ := CurveWeilBase.exists_weil (K := K) E
  exact ⟨R, inferInstance, inferInstance, ⟨⟨W.universal, W.represents⟩⟩⟩

theorem push_id (u : (E ⊗[K] R)ˣ) : push (AlgHom.id K R) u = u := by
  apply Units.ext
  change change E (AlgHom.id K R) u.val = u.val
  rw [change, Algebra.TensorProduct.map_id]
  rfl

theorem push_comp (f : R →ₐ[K] S) (g : S →ₐ[K] D) (u : (E ⊗[K] R)ˣ) :
    push (g.comp f) u = push g (push f u) :=
  Units.ext (change_comp f g u.val)

variable (W : Weil R E) (V : Weil S E)

/-- The unique comparison preserving the universal unit, with no basis or
finite-dimensionality hypothesis on either presentation. -/
theorem comparison :
    ∃! e : R ≃ₐ[K] S, push e.toAlgHom W.universal = V.universal := by
  obtain ⟨f, hf⟩ := (W.represents S).surjective V.universal
  obtain ⟨g, hg⟩ := (V.represents R).surjective W.universal
  change push f W.universal = V.universal at hf
  change push g V.universal = W.universal at hg
  have hfg : f.comp g = AlgHom.id K S := by
    apply (V.represents S).injective
    change push (f.comp g) V.universal = push (AlgHom.id K S) V.universal
    rw [push_comp, hg, hf, push_id]
  have hgf : g.comp f = AlgHom.id K R := by
    apply (W.represents R).injective
    change push (g.comp f) W.universal = push (AlgHom.id K R) W.universal
    rw [push_comp, hf, hg, push_id]
  refine ⟨AlgEquiv.ofAlgHom f g hfg hgf, hf, ?_⟩
  intro e he
  have h : e.toAlgHom = f := (W.represents S).injective (he.trans hf.symm)
  exact AlgEquiv.ext fun a => AlgHom.congr_fun h a

variable {W V} {f : R →ₐ[K] S}

theorem compare_points (h : push f W.universal = V.universal) (p : S →ₐ[K] K) :
    W.points (p.comp f) = V.points p := by
  change Units.mapEquiv (Algebra.TensorProduct.rid K K E).toMulEquiv
    (push (p.comp f) W.universal) =
    Units.mapEquiv (Algebra.TensorProduct.rid K K E).toMulEquiv (push p V.universal)
  rw [push_comp, h]

/-- Comparing representatives uses the same unit of E on both sides. -/
theorem same_unit (h : push f W.universal = V.universal) (u : Eˣ) :
    W.points.symm u = (V.points.symm u).comp f := by
  rw [Equiv.symm_apply_eq, compare_points h, Equiv.apply_symm_apply]

variable {F : Type} [CommRing F] [Algebra K F]

theorem commute (i : E →ₐ[K] F) (f : R →ₐ[K] S) (z : E ⊗[K] R) :
    change F f (Algebra.TensorProduct.map i (AlgHom.id K R) z) =
      Algebra.TensorProduct.map i (AlgHom.id K S) (change E f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul a r => rfl

/-- Individual split coordinates agree as regular functions, even before
evaluation at a rational point. -/
theorem compare_coordinate (h : push f W.universal = V.universal) (i : E →ₐ[K] L) :
    push f (W.coordinate i) = V.coordinate i := by
  apply Units.ext
  change change L f (Algebra.TensorProduct.map i (AlgHom.id K R) W.universal.val) =
    Algebra.TensorProduct.map i (AlgHom.id K S) V.universal.val
  rw [commute, ← h]
  rfl

/-- Transport along an identification of the finite algebra, for example
its decomposition into the factors of a punctured fibre. -/
def transport (W : Weil R E) (e : E ≃ₐ[K] F) : Weil R F where
  universal := Units.map (Algebra.TensorProduct.map e.toAlgHom
    (AlgHom.id K R)).toRingHom.toMonoidHom W.universal
  represents D _ _ := by
    let a : (E ⊗[K] D)ˣ ≃* (F ⊗[K] D)ˣ :=
      Units.mapEquiv (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := D))).toMulEquiv
    convert a.bijective.comp (W.represents D) using 1
    funext p
    exact Units.ext (commute e.toAlgHom p W.universal.val)

theorem transport_coordinate (W : Weil R E) (e : E ≃ₐ[K] F) (i : F →ₐ[K] L) :
    (transport W e).coordinate i = W.coordinate (i.comp e.toAlgHom) := by
  apply Units.ext
  change Algebra.TensorProduct.map i (AlgHom.id K R)
    (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K R) W.universal.val) =
      Algebra.TensorProduct.map (i.comp e.toAlgHom) (AlgHom.id K R) W.universal.val
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add]
  | tmul a x => rfl

theorem transport_points (W : Weil R E) (e : E ≃ₐ[K] F) (p : R →ₐ[K] K) :
    (transport W e).points p = Units.mapEquiv e.toMulEquiv (W.points p) := by
  apply Units.ext
  change Algebra.TensorProduct.rid K K F
    (change F p (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id K R) W.universal.val)) =
      e (Algebra.TensorProduct.rid K K E (change E p W.universal.val))
  rw [commute]
  generalize change E p W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add x y ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | tmul a x =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul,
      Algebra.TensorProduct.rid_tmul, map_smul]
    rfl

end Liu1912.CurveWeil
