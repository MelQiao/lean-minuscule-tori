module

public import CurveConjugation
public import CurveGaloisPoint
public import CurveExpansionRigid

/-! Tame local parameters for the cover of Construction 19.3(1), before
making any assumption about reflections or the order of a stabilizer. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory Curve Quadratic CurveGlobal
open scoped Pointwise

variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
  (π : X ⟶ Spec (.of ℂ)) [Smooth π]
  (f : Y ⟶ X) [AlgebraicGeometry.IsFinite f] [AlgebraicGeometry.Surjective f] [Smooth (f ≫ π)]
  (hdim : topologicalKrullDim X = 1)
  {G : Type} [Group G] [Finite G] (ρ : G →* Aut Y)
  (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) (he : EtaleOrbit f ρ)
  (y : Y) (hx : IsClosed {f y})

/-- The ramification index is calculated on the actual point stabilizer. -/
def inertiaSize (ρ : G →* Aut Y) (y : Y) : ℕ := Nat.card {g : G // (ρ g).asIso.hom y = y}

omit [AlgebraicGeometry.IsIntegral Y] in
theorem inertiaSize_pos : 0 < inertiaSize ρ y := by
  have : Nonempty {g : G // (ρ g).asIso.hom y = y} :=
    ⟨1, by rw [map_one]; rfl⟩
  exact Nat.card_pos

include hdim hf he hx in
set_option maxHeartbeats 1000000 in
theorem tame_parameter (d : completedAt (f y) ≃+* O) (hd : ComplexDisc π (f y) d) :
    ∃ dc : completedAt y ≃+* O, ComplexDisc (f ≫ π) y dc ∧
      ∀ r, dc (stalkPull f y r) =
        PowerSeries.expand (inertiaSize ρ y) (inertiaSize_pos ρ y).ne' (d r) := by
  have hnX := smooth_normal π hdim.le
  have hnY := smooth_normal_above π f hdim.le
  have hG := galois_of_open π f hdim ρ hf he
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) (by simp)
  let hV := hU.preimage f
  let hv := stable_preimage ρ f hf U
  let _ := (constants π U).toAlgebra
  let _ := (constants (f ≫ π) (f ⁻¹ᵁ U)).toAlgebra
  let _ := (f.app U).hom.toAlgebra
  let _ := deckAction ρ hv
  have : Nonempty U := ⟨⟨f y, hy⟩⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : Algebra.FiniteType ℂ Γ(Y, f ⁻¹ᵁ U) := finiteType_sections (f ≫ π) hV
  have : IsScalarTower ℂ Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := scalar_tower π f U
  have := dedekind_sections hU hdim.le hnX
  have := dedekind_above f hU hdim.le hnY
  have : Module.Finite Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := finite_sections f hU
  have : Module.IsTorsionFree Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := torsionFree_sections f U
  have hg : IsGaloisGroup G Γ(X, U) Γ(Y, f ⁻¹ᵁ U) := galois_sections ρ f hf hU hnX hG
  have := hg.commutes
  let p := (hU.primeIdealOf ⟨f y, hy⟩).asIdeal
  obtain ⟨hm, hp⟩ := closed_prime hU ⟨f y, hy⟩ hx (by rw [hdim]; exact zero_lt_one)
  let c : p.primesOver Γ(Y, f ⁻¹ᵁ U) := fibreEquiv f hU ⟨f y, hy⟩ ⟨y, rfl⟩
  have : (hV.primeIdealOf ⟨y, hy⟩).asIdeal.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal c.val p
  let a := sectionToStalk hU ⟨f y, hy⟩
  let b := sectionToStalk hV ⟨y, hy⟩
  have hab := (chart_iff π hU ⟨f y, hy⟩ d).mpr hd
  have stab (g : G) : g • c = c ↔ (ρ g).asIso.hom y = y :=
    Subtype.ext_iff.trans (deck_stabilizer ρ hv hV g ⟨y, hy⟩)
  have hc (dc : AdicCompletion c.val Γ(Y, f ⁻¹ᵁ U) ≃+* O) (hdc : ComplexChart c.val dc) :
      ComplexDisc (f ≫ π) y (b.symm.trans dc) := by
    apply (chart_iff (f ≫ π) hV ⟨y, hy⟩ _).mp
    intro z
    change dc (b.symm (b _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact hdc z
  have hpull (dc : AdicCompletion c.val Γ(Y, f ⁻¹ᵁ U) ≃+* O) (F : O →+* O)
      (e : dc.toRingHom.comp (CompletedFibre.baseMap p _ hp c) = F.comp (a.trans d).toRingHom) :
      ∀ r, (b.symm.trans dc) (stalkPull f y r) = F (d r) := by
    rw [baseMap_eq_pull] at e
    apply (pull_iff f hU hV y hy d (b.symm.trans dc) F).mp
    apply RingHom.ext
    intro z
    change dc (b.symm (b _)) = _
    rw [RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun e z
  have count : c.val.ramificationIdx Γ(X, U) = inertiaSize ρ y := by
    rw [ramificationIdx_eq_card_stabilizer G p c]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl G) stab)
  let φ := PowerSeries.expand (inertiaSize ρ y) (inertiaSize_pos ρ y).ne' (R := ℂ)
  obtain ⟨e, he'⟩ := exists_chart_above p hp c
  obtain ⟨v, hv', eq⟩ := realize_power p hp c (a.trans d) hab e he' φ.toRingHom
    (PowerSeries.expand_C _ _) (by rw [count]; exact PowerSeries.expand_X _ _)
  exact ⟨b.symm.trans v, hc v hv', hpull v φ.toRingHom eq⟩

end Liu1912.CurveScheme
