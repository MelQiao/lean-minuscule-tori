module

public import ArrowGeneric

/-! Split the generic finite algebra over H using an ordinary
specialization. The conclusion and its base changes refer only to
the given labelled F-embeddings, independently of this auxiliary place. -/

@[expose] public section
noncomputable section
namespace Liu1912.Arrow
open Target CurveWeilBase WithConv Coalgebra
open scoped TensorProduct
attribute [local instance 2400] CommRing.toCommSemiring CommSemiring.toSemiring
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {F H E S A M : Type} [Field F] [Field H] [Algebra F H]
  [CommRing E] [Algebra F E] [CommRing S] [Algebra F S]
  [CommRing A] [Bialgebra F A] [AddCommGroup M]
  (W : Model F S E)
  (e : AddMonoidAlgebra H M ≃ₐc[H] H ⊗[F] A)
  {n : ℕ} (u : Fin n → E →ₐ[F] H)

def sheets : H ⊗[F] E →ₐ[H] (Fin n → H) :=
  AlgHom.pi fun i => AlgHom.liftEquiv F H E H (u i)

theorem sheets_tmul (h : H) (a : E) (i : Fin n) :
    sheets u (h ⊗ₜ[F] a) i = h * u i a := rfl

theorem sheets_bijective [Module.Finite F E] {D : Type} [Field D] [Algebra F D]
    (v : H →ₐ[F] D) (s : Fin n → D ⊗[F] E →ₐ[D] D)
    (read : ∀ i a x, s i (a ⊗ₜ[F] x) = a * v (u i x))
    (bij : Function.Bijective (AlgHom.pi s : D ⊗[F] E →ₐ[D] (Fin n → D))) :
    Function.Bijective (sheets u) := by
  let m := Algebra.TensorProduct.map v (AlgHom.id F E)
  have mi : Function.Injective m :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E) v.toLinearMap v.injective
  have he (i) (z : H ⊗[F] E) : s i (m z) = v (sheets u z i) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, Pi.add_apply, map_add, ha, hb]
    | tmul a x =>
      dsimp only [m]
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, read, sheets_tmul, map_mul]
  have inj : Function.Injective (sheets u) := by
    intro a b h
    apply mi
    apply bij.injective
    exact funext fun i => (he i a).trans ((congrArg v (congrFun h i)).trans (he i b).symm)
  have eq := (AlgEquiv.ofBijective (AlgHom.pi s) bij).toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_pi] at eq
  have hr : Module.finrank H (H ⊗[F] E) = Module.finrank H (Fin n → H) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, eq]
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := (sheets u).toLinearMap)).mp inj⟩

variable {D : Type} [CommRing D] [Algebra H D] [Algebra F D] [IsScalarTower F H D]

def project (w : E →ₐ[F] H) : (E ⊗[F] D)ˣ →* Dˣ :=
  Units.map (Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F H D).comp w)
    (AlgHom.id F D) (fun _ _ => Commute.all _ _)).toRingHom.toMonoidHom

theorem project_sheet (q : H ⊗[F] S →ₐ[H] D) (i : Fin n) :
    project (u i) (push F ((AlgHom.liftEquiv F H S D).symm q) W.universal) =
      Units.map q.toRingHom.toMonoidHom (sheetUnit W (u i)) := by
  apply Units.ext
  change Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F H D).comp (u i))
      (AlgHom.id F D) _ (change F E _ W.universal.val) =
    q (Algebra.TensorProduct.map (u i) (AlgHom.id F S) W.universal.val)
  generalize W.universal.val = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul a b =>
    rw [change, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
      AlgHom.id_apply, AlgHom.id_apply, AlgHom.liftEquiv_symm_apply]
    change algebraMap H D (u i a) * _ = _
    rw [← q.commutes, ← map_mul]
    change q (((u i a) ⊗ₜ[F] (1 : S)) * (1 ⊗ₜ[F] b)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem project_bijective (split : Function.Bijective (sheets u)) :
    Function.Bijective (fun z : (E ⊗[F] D)ˣ => fun i => project (u i) z) := by
  let b := AlgEquiv.ofBijective (sheets u) split
  let t : (E ⊗[F] D) ≃ₐ[F] (Fin n → D) :=
    (Algebra.TensorProduct.comm F E D).trans <| AlgEquiv.restrictScalars F <|
      (Algebra.TensorProduct.cancelBaseChange F H H D E).symm.trans <|
      (Algebra.TensorProduct.congr (AlgEquiv.refl (R := H) (A₁ := D)) b).trans
        (Algebra.TensorProduct.piScalarRight H H D (Fin n))
  let r := (Units.mapEquiv t.toMulEquiv).trans MulEquiv.piUnits
  have h : (fun z : (E ⊗[F] D)ˣ => fun i => project (u i) z) = ⇑r := by
    funext z i
    apply Units.ext
    change Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom F H D).comp (u i))
        (AlgHom.id F D) _ z.val = t z.val i
    generalize z.val = a
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, Pi.add_apply, ha, hb]
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply]
      change algebraMap H D (u i x) * y =
        Algebra.TensorProduct.piScalarRight H H D (Fin n)
          (y ⊗ₜ[H] sheets u (1 ⊗ₜ[F] x)) i
      rw [Algebra.TensorProduct.piScalarRight_tmul_apply, sheets_tmul, one_mul, Algebra.smul_def]
  rw [h]
  exact r.bijective

theorem axes_exist (split : Function.Bijective (sheets u)) (i : Fin n) :
    ∃ δ, BasisAxis W δ u i := by
  let D₀ := AddMonoidAlgebra H ℤ
  let z (j : Fin n) : D₀ˣ := (AddMonoidAlgebra.of H ℤ).toHomUnits
    (Multiplicative.ofAdd (if j = i then 1 else 0))
  obtain ⟨w, hw⟩ := (project_bijective (D := D₀) u split).surjective z
  obtain ⟨p, hp⟩ := (W.represents D₀).surjective w
  change push F p W.universal = w at hp
  let q := AlgHom.liftEquiv F H S D₀ p
  refine ⟨q, fun j => ?_⟩
  have he := project_sheet W u q j
  rw [show (AlgHom.liftEquiv F H S D₀).symm q = p from Equiv.symm_apply_apply _ _, hp] at he
  exact congrArg Units.val (he.symm.trans (congrFun hw j))

end Liu1912.Arrow
