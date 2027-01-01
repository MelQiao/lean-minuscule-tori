module

public import CurveReadGerm
public import CurveTwistedFrame

/-! Extend the *whole* W-characteristic equation on the auxiliary
sheet, including over the discriminant. The smaller full invariant
ring was sufficient to obtain integrality. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

def stalkConstants {Y : Scheme.{0}} (π : Y ⟶ Spec (.of ℂ)) (y : Y) :
    ℂ →+* Y.presheaf.stalk y :=
  (pointPull π (rfl : π y = π y)).comp
    (((Spec (.of ℂ)).presheaf.germ ⊤ (π y) (by simp)).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}

variable [Finite Δ] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Z]
    [AlgebraicGeometry.IsFinite d₀] [AlgebraicGeometry.Surjective d₀] [Etale d₀] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V] [Smooth π]
    (hdim : topologicalKrullDim X = 1)
    (tor : ∀ z : Z, IsClosed {d₀ z} → ∀ w : Z, d₀ w = d₀ z →
      ∃! g : Δ, (σ g).asIso.hom z = w)

variable {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {i : V ⟶ Y} [IsOpenImmersion i] {f : Y ⟶ X} [AlgebraicGeometry.Surjective f]
    {sq : i ≫ f = q} {x : X} {y : Y} (F : Pair η π base E x)
    {v : Functions M →+* Y.presheaf.stalk y}

theorem Pair.read_scalar
    (H : letI := action (symmetries η)
      Reads i f sq (F.toFrame hdim tor) v) (a : ℂ) :
    v (algebraMap ℂ (Functions M) a) = stalkConstants (f ≫ π) y a := by
  let _ := action (symmetries η)
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ F.U)).toAlgebra
  have e : i ≫ f ≫ π = q ≫ π := by rw [← Category.assoc, sq]
  exact Reads.pulled H (f ≫ π) e (S := ⊤) (by simp) (rfl : (f ≫ π) y = (f ≫ π) y)
    ((Scheme.ΓSpecIso (.of ℂ)).inv a) _ (by simp) ((cartanPoint P _ F.t).commutes a)

theorem Pair.read_weyl
    (H : letI := action (symmetries η)
      Reads i f sq (F.toFrame hdim tor) v) {aux : Y ⟶ Z} (ep : i ≫ aux = E.map)
    {z : Z} (ea : aux y = z) (hz : d₀ z = x) (b : weylRing P) :
    v b.val = pointPull aux ea (Z.presheaf.germ (d₀ ⁻¹ᵁ F.U) z
      (show d₀ z ∈ F.U from hz.symm ▸ F.mem) (F.h b)) := by
  let _ := action (symmetries η)
  exact Reads.pulled H aux ep (S := d₀ ⁻¹ᵁ F.U)
    (show d₀ z ∈ F.U from hz.symm ▸ F.mem) ea (F.h b) b.val (E.domain F.U).le (F.over b)


variable [Finite (GroupOf η)] [AlgebraicGeometry.IsFinite f] [Smooth (f ≫ π)]
    (hi : DenseRange i) (hy : f y = x) {aux : Y ⟶ Z} (ep : i ≫ aux = E.map)
    {z : Z} (ea : aux y = z) (hz : d₀ z = x)

include hi hy ep in
theorem Pair.stalk_vector :
    letI := action (symmetries η)
    letI := (stalkConstants (f ≫ π) y).toAlgebra
    ∃! a : N ⊗[ℂ] (Y.presheaf.stalk y),
      Reads i f sq (F.toFrame hdim tor) (cartanPoint P _ a).toRingHom ∧
      ∀ b : weylRing P, cartanPoint P _ a b.val =
        pointPull aux ea (Z.presheaf.germ (d₀ ⁻¹ᵁ F.U) z
          (show d₀ z ∈ F.U from hz.symm ▸ F.mem) (F.h b)) := by
  let _ := action (symmetries η)
  let _ := (stalkConstants (f ≫ π) y).toAlgebra
  let _ := integral η
  let _ := smooth_normal_above π f hdim.le y
  obtain ⟨v, hv, _⟩ := Reads.exists (sq := sq) (F := F.toFrame hdim tor) hi hy
  let φ : Functions M →ₐ[ℂ] Y.presheaf.stalk y := ⟨v, F.read_scalar hdim tor hv⟩
  refine ⟨(cartanPoint P _).symm φ, ?_, fun a h => ?_⟩
  · dsimp only
    rw [Equiv.apply_symm_apply]
    exact ⟨hv, F.read_weyl hdim tor hv ep ea hz⟩
  · apply (cartanPoint P _).injective
    rw [Equiv.apply_symm_apply]
    exact AlgHom.ext fun b => DFunLike.congr_fun (Reads.unique h.1 hv) b


end Liu1912.Cartan.Based
