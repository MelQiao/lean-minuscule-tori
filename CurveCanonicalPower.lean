module

public import CurveDifferentials

/-! Use the geometric genus bound and the degree of the invariant
polynomial to deduce the existence of a branch. This requires no
numerical degree formula for the canonical divisor. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based
open Function
open AlgebraicGeometry CategoryTheory CurveScheme TensorProduct


theorem scalar_transition {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (e e' : A ≃ₗ[A] M) (u : Aˣ) (hu : e u.val = e' 1) (x y : A)
    (h : x • e 1 = y • e' 1) : x = u.val * y := by
  apply e.injective
  rw [← hu, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm y] at h
  exact h

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (P : RootPairing R ℂ M N)

variable {P} {Δ : Type} [Group Δ] {η : Δ →* P.Aut}
variable [Fintype R] [Module.Finite ℂ M] {X V Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {q : V ⟶ X} {τ : GroupOf η →* Aut V} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    {base : ∀ g, (τ g).asIso.hom ≫ q = q}
    {E : Auxiliary q τ (diagram η) d₀ σ}
    {U : X.Opens} (H : CanonicalFamily η π base E U)

def CanonicalFamily.differentials : DifferentialAtlas π where
  U x := (H.pair x.val x.property).U
  mem x := (H.pair x.val x.property).mem
  affine x := (H.pair x.val x.property).affine
  frame x := H.frame x.val x.property

variable [X.IsSeparated] [AlgebraicGeometry.IsIntegral X] [Etale q]
    [Nonempty V] [TopologicalSpace.NoetherianSpace V]
    (v : H.differentials.Sections) (hv : H.differentials.agree v)

include hv in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem CanonicalFamily.joint_transition (x y : {x : X // IsClosed {x}}) :
    let F := H.pair x.val x.property
    let J := H.pair y.val y.property
    ∃ u : Γ(X, F.U ⊓ J.U)ˣ,
      X.presheaf.map (homOfLE inf_le_left).op (v x) = u.val *
        X.presheaf.map (homOfLE inf_le_right).op (v y) ∧
      X.presheaf.map (homOfLE inf_le_left).op F.discriminant = u.val ^ Fintype.card R *
        X.presheaf.map (homOfLE inf_le_right).op J.discriminant := by
  let F := H.pair x.val x.property
  let J := H.pair y.val y.property
  let _ := (constants π (F.U ⊓ J.U)).toAlgebra
  let _ := (overlapPull q F.U J.U).toAlgebra
  obtain ⟨e, he⟩ := (H.frame x.val x.property).basis _ inf_le_left (F.affine.inf J.affine)
  obtain ⟨e', he'⟩ := (H.frame y.val y.property).basis _ inf_le_right (F.affine.inf J.affine)
  have h := H.form x.val x.property y.val y.property
  unfold Pair.same_form at h
  dsimp only at h
  rw [← he, ← he'] at h
  obtain ⟨u, hu, m⟩ := tensor_transition e e' _ _ h
  refine ⟨u, scalar_transition e e' u hu _ _ ?_, F.change_discriminant J u m⟩
  rw [he, he']
  exact hv x y


omit [X.IsSeparated] in
theorem generic_transition {A B : X.Opens} {x y : X} (hx : x ∈ A) (hy : y ∈ B)
    (h : genericPoint X ∈ A ⊓ B) (a : Γ(X, A)) (b : Γ(X, B)) (u : Γ(X, A ⊓ B))
    (eq : X.presheaf.map (homOfLE inf_le_left).op a =
      u * X.presheaf.map (homOfLE inf_le_right).op b) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ A x hx a) =
      X.presheaf.germ _ (genericPoint X) h u *
        algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ B y hy b) := by
  have : Nonempty A := ⟨⟨x, hx⟩⟩
  have : Nonempty B := ⟨⟨y, hy⟩⟩
  have e := congrArg (X.presheaf.germ _ (genericPoint X) h).hom eq
  rw [map_mul] at e
  simp only [TopCat.Presheaf.germ_res_apply] at e
  rw [X.algebraMap_germ_eq_germToFunctionField, X.algebraMap_germ_eq_germToFunctionField]
  exact e

include hv in
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem CanonicalFamily.joint_germ (x : X) (hx : IsClosed {x}) (y : X) (hy : IsClosed {y}) :
    let F := H.pair x hx
    let J := H.pair y hy
    ∃ u : X.functionField, u ≠ 0 ∧
      algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ F.U x F.mem (v ⟨x, hx⟩)) =
        u * algebraMap (X.presheaf.stalk y) X.functionField
          (X.presheaf.germ J.U y J.mem (v ⟨y, hy⟩)) ∧
      algebraMap (X.presheaf.stalk x) X.functionField F.germ =
        u ^ Fintype.card R * algebraMap (X.presheaf.stalk y) X.functionField J.germ := by
  let F := H.pair x hx
  let J := H.pair y hy
  have h : genericPoint X ∈ F.U ⊓ J.U :=
    ⟨((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open F.U.isOpen F.mem,
      ((genericPoint_spec X).specializes (Set.mem_univ y)).mem_open J.U.isOpen J.mem⟩
  obtain ⟨u, hu, hd⟩ := H.joint_transition v hv ⟨x, hx⟩ ⟨y, hy⟩
  let g := (X.presheaf.germ _ (genericPoint X) h).hom
  refine ⟨g u.val, (u.isUnit.map g).ne_zero, generic_transition F.mem J.mem h _ _ _ hu, ?_⟩
  rw [← map_pow]
  exact generic_transition F.mem J.mem h _ _ _ hd

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
theorem CanonicalFamily.branch [Nonempty R] [IsProper π] (hg : 2 ≤ H.differentials.genus) :
    ∃ x : X, IsClosed {x} ∧ x ∉ U := by
  have := compactSpace_of_universallyClosed π
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  obtain ⟨a, ha, ⟨y, hy⟩, zero⟩ := H.differentials.vanishing hg ⟨x, hx⟩
  let b (z : X) (hz : IsClosed {z}) :=
    X.presheaf.germ _ z (H.pair z hz).mem (a ⟨z, hz⟩)
  obtain ⟨w, hw, hn⟩ := power_zero π (Fintype.card R) Fintype.card_pos b
    (fun z hz => (H.pair z hz).germ) (H.joint_germ a ha) ⟨y.val, y.property, hy⟩ ⟨x, hx, zero⟩
  exact ⟨w, hw, mt (H.regular w hw).mp hn⟩


end Liu1912.Cartan.Based
