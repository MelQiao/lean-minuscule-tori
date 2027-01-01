module

public import FibreQuotient

/-! Generic sheet projections are distinct even when their contractions
at a closed point coincide. -/

@[expose] public section
noncomputable section
namespace Liu1912.Fibre.Affine

variable (G : Type) [Group G] {A B I : Type} [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B] [MulAction G I]
  [Finite G] [FaithfulSMul G B] [IsDomain B]

/-- Sum the translates of a function supported on one copy of Spec B.
Independence of the automorphisms recovers the coefficient of the identity. -/
theorem projection_injective :
    Function.Injective (projection G (A := A) (B := B) (I := I)) := by
  classical
  let _ := Fintype.ofFinite G
  intro i j hij
  let f (x : B) (k : I) := ∑ g : G, if g • i = k then g • x else 0
  have hf (x : B) : f x ∈ invariant G A B I := by
    intro h
    funext k
    change h • f x (h⁻¹ • k) = f x k
    unfold f
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp only [smul_ite, smul_zero, eq_inv_smul_iff, show Equiv.mulLeft h g = h * g from rfl, mul_smul]
  have independent : LinearIndependent B (fun (g : G) (x : B) => g • x) :=
    (linearIndependent_monoidHom B B).comp
      (fun g : G => (MulSemiringAction.toRingHom G B g).toMonoidHom)
      (fun _ _ e => FaithfulSMul.eq_of_smul_eq_smul (α := B) (fun x => DFunLike.congr_fun e x))
  let coeff (k : I) (g : G) : B := if g • i = k then 1 else 0
  have eq : coeff i 1 = coeff j 1 := by
    refine (Fintype.linearIndependent_iffₛ.mp independent) (coeff i) (coeff j) ?_ 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [coeff, ite_smul, one_smul, zero_smul]
    exact DFunLike.congr_fun hij ⟨f x, hf x⟩
  by_contra h
  simp [coeff, h] at eq

end Liu1912.Fibre.Affine
