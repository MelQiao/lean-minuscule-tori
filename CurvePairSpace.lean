module

public import CurveTwistedMove
public import CurvePairAlgebra

/-! An affine chart for the actual scheme of pairs over the regular
locus. The input is the fibre product of rings, not a count of its points. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {x : X} (F : Pair η π base E x)

def Pair.pushout : Prop :=
  letI := (constants (d₀ ≫ π) (d₀ ⁻¹ᵁ F.U)).toAlgebra
  PairAlgebra F.h.toRingHom (E.pull F.U) (sectionMap P π q F.U F.t) F.over

def Pair.affinePairs : Prop :=
  IsAffineOpen (q ⁻¹ᵁ F.U) ∧ IsUnit F.discriminant ∧ F.pushout

@[instance_reducible] def Pair.weylDeck : MulSemiringAction P.weylGroup Γ(V, q ⁻¹ᵁ F.U) :=
  deckAction (τ.comp (embed η)) (stable_preimage _ q (fun w => base (embed η w)) F.U)

theorem Pair.weyl_pull (w : P.weylGroup) (a : Γ(Z, d₀ ⁻¹ᵁ F.U)) :
    letI := F.weylDeck
    w • E.pull F.U a = E.pull F.U a := by
  change deckMap τ (stable_preimage τ q base F.U) (embed η w⁻¹) (E.pull F.U a) = _
  rw [← E.pull_move F.U base, show diagram η (embed η w⁻¹) = 1 from rfl, deckMap_one]
  rfl

theorem Pair.weyl_move (w : P.weylGroup) (b : Functions M) :
    letI := F.weylDeck
    w • sectionMap P π q F.U F.t b = sectionMap P π q F.U F.t (transport w.val b) := by
  change deckMap τ (stable_preimage τ q base F.U) (embed η w⁻¹) (sectionMap P π q F.U F.t b) = _
  rw [section_move P π q F.U τ base (symmetries η) F.t _ (F.linear _),
    ← map_inv, inv_inv, restrict_action]

theorem Pair.regular (e : F.affinePairs) :
    IsUnit (sectionMap P π q F.U F.t (allRoots P)) := by
  have h := F.over (weylDisc P)
  rw [← F.disc_eq, E.pull_over] at h
  exact h.symm ▸ e.2.1.map (q.app F.U).hom

theorem Pair.weyl_scalar :
    letI := F.weylDeck
    letI := (E.pull F.U).toAlgebra
    SMulCommClass P.weylGroup Γ(Z, d₀ ⁻¹ᵁ F.U) Γ(V, q ⁻¹ᵁ F.U) :=
  letI := F.weylDeck
  commutes_of_fixed _ F.weyl_pull

variable [P.IsCrystallographic] [P.IsReduced] (B : P.Base) {r : ℕ} (ι : Fin r ≃ B.support)
    (e : F.affinePairs)

include B ι e in
theorem Pair.weyl_invariant :
    letI := F.weylDeck
    letI := (E.pull F.U).toAlgebra
    Injective (E.pull F.U) ∧
    Algebra.IsInvariant Γ(Z, d₀ ⁻¹ᵁ F.U) Γ(V, q ⁻¹ᵁ F.U) P.weylGroup := by
  let _ := F.weylDeck
  have := Finite.of_injective _ (perm_faithful B ι)
  let _ := (constants (d₀ ≫ π) (d₀ ⁻¹ᵁ F.U)).toAlgebra
  exact pair_invariants F.h.toRingHom _ _ F.over e.2.2 F.weyl_pull F.weyl_move

variable [LocallyOfFiniteType (q ≫ π)]

include B ι e in
theorem Pair.disjoint (w : P.weylGroup) (hw : w ≠ 1) :
    letI := F.weylDeck
    Ideal.span (Set.range fun b : Γ(V, q ⁻¹ᵁ F.U) => w • b - b) = ⊤ := by
  let _ := F.weylDeck
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ F.U)).toAlgebra
  have := finiteType_sections (q ≫ π) e.1
  exact free_regular B ι _ F.weyl_move (F.regular e) w hw

include B ι e in
theorem Pair.aux_etale :
    (E.pull F.U).Finite ∧ (E.pull F.U).Etale := by
  let _ := F.weylDeck
  let _ := (constants (q ≫ π) (q ⁻¹ᵁ F.U)).toAlgebra
  let _ := (constants (d₀ ≫ π) (d₀ ⁻¹ᵁ F.U)).toAlgebra
  let _ := (E.pull F.U).toAlgebra
  have := finiteType_sections (q ≫ π) e.1
  obtain ⟨h, he⟩ := pair_finite_etale F.h.toRingHom _ _ F.over e.2.2 F.weyl_pull
    F.weyl_move B ι (F.regular e)
  exact ⟨h, RingHom.etale_algebraMap.mpr he⟩

include B ι e in
theorem Pair.base_etale [Etale d₀] [AlgebraicGeometry.IsFinite d₀] :
    (q.app F.U).hom.Finite ∧ (q.app F.U).hom.Etale := by
  have eq : (q.app F.U).hom = (E.pull F.U).comp (d₀.app F.U).hom :=
    RingHom.ext fun a => (E.pull_over F.U a).symm
  have hd := d₀.etale_appLE F.affine (F.affine.preimage d₀) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hd
  obtain ⟨h, he⟩ := F.aux_etale B ι e
  rw [eq]
  exact ⟨h.comp (d₀.finite_app _ F.affine), RingHom.Etale.stableUnderComposition _ _ hd he⟩

end Liu1912.Cartan.Based
