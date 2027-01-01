module

public import CurveCartanFrame

/-! Pull the Cartan functions back from V to the function field of
a chosen model or a single component. Equivariance is only required for
automorphisms preserving this component. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y V A : Scheme.{0}} {G : Type} [Group G]
    {D P : Type} [CommRing D] [CommRing P] [Algebra D P] [MulSemiringAction G P]
    {q : V ⟶ X} {τ : G →* Aut V}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (k : A ⟶ Y) [IsOpenImmersion k] (l : A ⟶ V)
    {a : A} (ha : k a = genericPoint Y)
    (f : Y ⟶ X) [AlgebraicGeometry.Surjective f] (sq : k ≫ f = l ≫ q)
    {x : X} (F : Frame q τ D P x)

def read : P →+* Y.functionField :=
  (evaluation k l ha).comp (F.value _ (base_image k l ha f q sq))

theorem read_over (d : D) :
    read k l ha f sq F (algebraMap D P d) =
      genericPull f (algebraMap (X.presheaf.stalk x) X.functionField (F.base d)) := by
  rw [read, RingHom.comp_apply, Frame.over_value, base_evaluation k l ha f q sq]

theorem read_move (e : Y ⟶ Y) [AlgebraicGeometry.Surjective e] (g : G)
    (m : A ⟶ A) (ek : k ≫ e = m ≫ k) (ej : l ≫ (τ g).asIso.hom = m ≫ l) (b : P) :
    genericPull e (read k l ha f sq F b) = read k l ha f sq F (g⁻¹ • b) := by
  rw [read, RingHom.comp_apply, RingHom.comp_apply, move_evaluation k l ha e _ m ek ej,
    Frame.move_value]

theorem read_change {R : Type} (α : R → P) {x' : X} (L : Frame q τ D P x')
    (h : F.overlap α L) :
    ∃ u : Y.functionField, u ≠ 0 ∧ ∀ b,
      read k l ha f sq F (α b) = u * read k l ha f sq L (α b) :=
  F.change_value (base_image k l ha f q sq) α L h (evaluation k l ha)

theorem generic_lift (h : DenseRange k) : ∃ a : A, k a = genericPoint Y := by
  have := h.nonempty
  have hne := Set.range_nonempty k
  exact ((genericPoint_spec Y).mem_open_set_iff k.isOpenEmbedding.isOpen_range).mpr
    (by simpa using hne)

end Liu1912.Cartan
