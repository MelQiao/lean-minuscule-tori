module

public import CurveRootTransport

/-! The extension is forced by the generic Cartan vector. A component
already regular on the model can be computed on the actual stalk,
even if the chosen point is outside the original regular open. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme CurveGlobal Quadratic
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X Y V : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {i : V ⟶ Y} [IsOpenImmersion i] {f : Y ⟶ X} [AlgebraicGeometry.Surjective f]
    {sq : i ≫ f = q} {x : X} {F : Frame q τ D P x} {y : Y}

theorem Reads.exists [Algebra.IsIntegral D P] [IsIntegrallyClosed (Y.presheaf.stalk y)]
    (hi : DenseRange i) (hy : f y = x) :
    ∃! v : P →+* Y.presheaf.stalk y, Reads i f sq F v := by
  obtain ⟨a, ha⟩ := generic_lift i hi
  let e := sq.trans (Category.id_comp q).symm
  obtain ⟨v, hv, _⟩ := extend_invariants ((pointPull f hy).comp F.base)
    (read i (𝟙 V) ha f e F) (fun b =>
      (read_over i (𝟙 V) ha f e F b).trans (genericPull_point f hy (F.base b)))
  have h : Reads i f sq F v := ⟨a, ha, hv⟩
  exact ⟨v, h, fun _ h' => h'.unique h⟩

theorem Reads.germ {v : P →+* Y.presheaf.stalk y} (h : Reads i f sq F v)
    {S : Y.Opens} (hy : y ∈ S) (a : Γ(Y, S)) (b : P)
    (le : q ⁻¹ᵁ F.U ≤ i ⁻¹ᵁ S) (e : F.t b = i.appLE S _ le a) :
    v b = Y.presheaf.germ S y hy a := by
  have : Nonempty S := ⟨⟨y, hy⟩⟩
  have hu := ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_open S.isOpen hy
  obtain ⟨c, hc, hv⟩ := h
  have hq : q c = genericPoint X := by
    rw [← sq, Scheme.Hom.comp_apply, hc, generic_image]
  apply IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  rw [hv, Y.algebraMap_germ_eq_germToFunctionField hy]
  apply (componentField i hc).injective
  change componentField i hc ((componentField i hc).symm (pointPull (𝟙 V) (rfl : (𝟙 V) c = c)
      (F.value c hq b))) = pointPull i hc (Y.presheaf.germ S (genericPoint Y) hu a)
  rw [RingEquiv.apply_symm_apply, pointPull_germ i hc le hu (F.above hq)]
  change pointPull (𝟙 V) rfl (V.presheaf.germ _ c (F.above hq) (F.t b)) = _
  rw [e]
  refine (pointPull_germ (𝟙 V) (rfl : (𝟙 V) c = c) (V := q ⁻¹ᵁ F.U) le_rfl
    (F.above hq) (F.above hq) _).trans ?_
  have hid : Scheme.Hom.appLE (𝟙 V) (q ⁻¹ᵁ F.U) (q ⁻¹ᵁ F.U) le_rfl = 𝟙 _ := by
    exact (Scheme.Hom.appLE_eq_app (𝟙 V) (U := q ⁻¹ᵁ F.U)).trans (by simp)
  rw [hid]
  rfl


theorem Reads.pulled {v : P →+* Y.presheaf.stalk y} (h : Reads i f sq F v)
    {Z : Scheme.{0}} {p : V ⟶ Z} (aux : Y ⟶ Z) (ep : i ≫ aux = p)
    {S : Z.Opens} {z : Z} (hz : z ∈ S) (ea : aux y = z)
    (a : Γ(Z, S)) (b : P) (le : q ⁻¹ᵁ F.U ≤ p ⁻¹ᵁ S) (e : F.t b = p.appLE S _ le a) :
    v b = pointPull aux ea (Z.presheaf.germ S z hz a) := by
  subst p
  have hm : y ∈ aux ⁻¹ᵁ S := show aux y ∈ S from ea.symm ▸ hz
  rw [pointPull_germ aux ea le_rfl hz hm]
  refine h.germ hm _ b le ?_
  rw [e]
  exact congrArg (fun l : Γ(Z, S) ⟶ Γ(V, q ⁻¹ᵁ F.U) => l a)
    (Scheme.Hom.appLE_comp_appLE i aux S (aux ⁻¹ᵁ S) _ le_rfl le).symm


end Liu1912.Cartan
