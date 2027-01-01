module

public import CurveGenericSection

/-! The local data in a frame of ω. The original regular open V may
have several components. Its two projections give functions on V, not
on a completion or on the normalization. The invariants can be taken
under the full group even when the diagram cover has no section on
the chosen open. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y V A : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}

structure Frame (q : V ⟶ X) (τ : G →* Aut V) (D P : Type)
    [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P] (x : X) where
  U : X.Opens
  mem : x ∈ U
  h : D →+* Γ(X, U)
  t : P →+* Γ(V, q ⁻¹ᵁ U)
  over : ∀ d, t (algebraMap D P d) = q.app U (h d)
  stable : ∀ g, q ⁻¹ᵁ U ≤ (τ g).asIso.hom ⁻¹ᵁ (q ⁻¹ᵁ U)
  move : ∀ g b, (τ g).asIso.hom.appLE _ _ (stable g) (t b) = t (g⁻¹ • b)

variable {x x' : X} (F : Frame q τ D P x)

def Frame.base : D →+* X.presheaf.stalk x :=
  (X.presheaf.germ F.U x F.mem).hom.comp F.h

def Frame.overlap {R : Type} (α : R → P) (L : Frame q τ D P x') : Prop :=
  ∃ u : Γ(V, (q ⁻¹ᵁ F.U) ⊓ (q ⁻¹ᵁ L.U))ˣ, ∀ b,
    V.presheaf.map (homOfLE inf_le_left).op (F.t (α b)) =
    u.val * V.presheaf.map (homOfLE inf_le_right).op (L.t (α b))

variable [AlgebraicGeometry.IsIntegral X] {v : V} (hv : q v = genericPoint X)

include hv in
theorem Frame.above : v ∈ q ⁻¹ᵁ F.U := by
  change q v ∈ F.U
  rw [hv]
  exact ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open F.U.isOpen F.mem

def Frame.value (v : V) (hv : q v = genericPoint X) : P →+* V.presheaf.stalk v :=
  (V.presheaf.germ _ v (F.above hv)).hom.comp F.t

theorem Frame.over_value (d : D) :
    F.value v hv (algebraMap D P d) = pointPull q hv
      (algebraMap (X.presheaf.stalk x) X.functionField (F.base d)) := by
  have : Nonempty F.U := ⟨⟨x, F.mem⟩⟩
  have hu : genericPoint X ∈ F.U :=
    ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open F.U.isOpen F.mem
  rw [Frame.base, RingHom.comp_apply, X.algebraMap_germ_eq_germToFunctionField]
  change V.presheaf.germ _ v (F.above hv) (F.t _) = pointPull q hv
    (X.presheaf.germ _ (genericPoint X) hu (F.h d))
  rw [F.over, pointPull_germ q hv le_rfl hu (F.above hv), Scheme.Hom.appLE_eq_app]

theorem Frame.move_value (g : G) (e : (τ g).asIso.hom v = v) (b : P) :
    pointPull (τ g).asIso.hom e (F.value v hv b) = F.value v hv (g⁻¹ • b) := by
  change pointPull _ e (V.presheaf.germ _ v (F.above hv) (F.t b)) =
    V.presheaf.germ _ v (F.above hv) (F.t _)
  rw [pointPull_germ _ e (F.stable g) (F.above hv) (F.above hv), F.move]

theorem Frame.change_value {R : Type} (α : R → P) (L : Frame q τ D P x')
    (he : F.overlap α L) {E : Type} [Field E] (j : V.presheaf.stalk v →+* E) :
    ∃ u : E, u ≠ 0 ∧ ∀ b, j (F.value v hv (α b)) = u * j (L.value v hv (α b)) := by
  obtain ⟨u, hu⟩ := he
  let W := (q ⁻¹ᵁ F.U) ⊓ (q ⁻¹ᵁ L.U)
  have hw : v ∈ W := ⟨F.above hv, L.above hv⟩
  let g := (V.presheaf.germ W v hw).hom
  refine ⟨j (g u.val), (u.isUnit.map (j.comp g)).ne_zero, fun b => ?_⟩
  have eq := congrArg g (hu b)
  rw [map_mul] at eq
  simp only [g, TopCat.Presheaf.germ_res_apply] at eq
  exact (congrArg j eq).trans (map_mul j _ _)

end Liu1912.Cartan
