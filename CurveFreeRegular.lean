module

public import CurveInvariantChange
public import CurveCartanDisc
public import CurveCartanOpen

/-! Away from the discriminant, no nonidentity Weyl graph meets
the diagonal. Detect intersections at complex points, including
in the presence of nilpotents. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


section
variable {A W : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [Group W] [MulSemiringAction W A]

theorem difference_top (w : W)
    (free : ∀ χ : A →+* ℂ, (∀ x, χ (w • x) = χ x) → False) :
    Ideal.span (Set.range fun x : A => w • x - x) = ⊤ := by
  by_contra h
  obtain ⟨p, hp, e⟩ := Ideal.exists_le_maximal _ h
  let _ := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ p)
  let k := RingEquiv.ofBijective (algebraMap ℂ (A ⧸ p))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ))
  apply free (k.symm.toRingHom.comp (Ideal.Quotient.mk p))
  intro x
  exact congrArg k.symm (Ideal.Quotient.eq.mpr (e (Ideal.subset_span ⟨x, rfl⟩)))

theorem free_closed (w : W) (p : Ideal A) [p.IsMaximal]
    (constants : ∀ z, w • algebraMap ℂ A z = algebraMap ℂ A z)
    (h : ∀ x ∈ p, w • x ∈ p) :
    Ideal.span (Set.range fun x : A => w • x - x) ≠ ⊤ := by
  intro he
  apply (inferInstance : p.IsPrime).ne_top
  rw [← top_le_iff, ← he, Ideal.span_le]
  rintro _ ⟨x, rfl⟩
  change w • x - x ∈ p
  obtain ⟨z, hz⟩ := CurveDisc.residue p x
  have q := h _ hz
  rw [smul_sub, constants] at q
  simpa only [sub_sub_sub_cancel_right] using p.sub_mem q hz
end

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    [Fintype R] [P.IsCrystallographic] [P.IsReduced]
    (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [MulSemiringAction P.weylGroup A] (t : Functions M →+* A)
    (move : ∀ (w : P.weylGroup) b, w • t b = t (transport w.val b))
    (reg : IsUnit (t (allRoots P)))

include B ι t move reg in
theorem free_regular (w : P.weylGroup) (hw : w ≠ 1) :
    Ideal.span (Set.range fun x : A => w • x - x) = ⊤ := by
  apply difference_top
  intro χ fix
  let v := χ.comp t
  have hr : IsUnit (∏ a, v (linearRoot P a)) := by
    rw [← map_prod]
    exact reg.map χ
  have hg : w ∈ Subgroup.closure (Set.range (walls (MonoidHom.id P.weylGroup) B ι)) := by
    rw [← full_image]
    exact ⟨w, rfl⟩
  apply hw
  apply (canonicalInstance B ι).free w hg _ (equations_map (linear_equations (P := P)) v)
    (fun a => (IsUnit.prod_univ_iff.mp hr a).ne_zero)
  intro a
  have h : linearRoot P (w • a) = transport w.val (linearRoot P a) :=
    transport_root P.weylGroup.subtype w a
  change χ (t (linearRoot P (w • a))) = χ (t (linearRoot P a))
  rw [h, ← move, fix]

end Liu1912.Cartan.Based
