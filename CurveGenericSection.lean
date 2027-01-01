module

public import CurveCartanOpen

/-! Read functions on the original, possibly disconnected regular
cover V at the generic point of a single component. Compatibility is
proved on germs, so no identification of the function field of V with
a field is made. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme

variable {X Y A V : Scheme.{0}}

theorem point_square {B : Scheme.{0}} (r : A ⟶ Y) (f : Y ⟶ B) (l : A ⟶ V) (q : V ⟶ B)
    (sq : r ≫ f = l ≫ q) {a : A} {y : Y} {v : V} {b : B}
    (hr : r a = y) (hf : f y = b) (hl : l a = v) (hq : q v = b)
    (z : B.presheaf.stalk b) :
    pointPull r hr (pointPull f hf z) = pointPull l hl (pointPull q hq z) := by
  obtain ⟨U, hu, s, rfl⟩ := B.presheaf.exists_germ_eq z
  have hy : y ∈ f ⁻¹ᵁ U := show f y ∈ U from hf.symm ▸ hu
  have hv : v ∈ q ⁻¹ᵁ U := show q v ∈ U from hq.symm ▸ hu
  have ha : a ∈ (r ≫ f) ⁻¹ᵁ U := show f (r a) ∈ U from hr.symm ▸ hy
  have hle : (r ≫ f) ⁻¹ᵁ U ≤ l ⁻¹ᵁ (q ⁻¹ᵁ U) := by rw [sq]; exact le_rfl
  rw [pointPull_germ f hf le_rfl hu hy, pointPull_germ q hq le_rfl hu hv,
    pointPull_germ r hr le_rfl hy ha, pointPull_germ l hl hle hv ha]
  have he : (r ≫ f).appLE U ((r ≫ f) ⁻¹ᵁ U) le_rfl =
      (l ≫ q).appLE U ((r ≫ f) ⁻¹ᵁ U) hle := by
    exact (show ∀ (j k : A ⟶ B), j = k → ∀ (S : A.Opens) (m : S ≤ j ⁻¹ᵁ U)
      (n : S ≤ k ⁻¹ᵁ U), j.appLE U S m = k.appLE U S n from
      by rintro j _ rfl S m n; rfl) _ _ sq _ _ _
  apply congrArg (A.presheaf.germ ((r ≫ f) ⁻¹ᵁ U) a ha).hom
  exact congrArg (fun i : Γ(B, U) ⟶ Γ(A, (r ≫ f) ⁻¹ᵁ U) => i s)
    ((Scheme.Hom.appLE_comp_appLE r f U (f ⁻¹ᵁ U) ((r ≫ f) ⁻¹ᵁ U) le_rfl le_rfl).trans
      (he.trans (Scheme.Hom.appLE_comp_appLE l q U (q ⁻¹ᵁ U) _ le_rfl hle).symm))

variable [AlgebraicGeometry.IsIntegral Y] (k : A ⟶ Y) [IsOpenImmersion k] (l : A ⟶ V)
    {a : A} (ha : k a = genericPoint Y)

def componentField : Y.functionField ≃+* A.presheaf.stalk a :=
  RingEquiv.ofBijective (pointPull k ha) (ConcreteCategory.bijective_of_isIso
    ((Y.presheaf.stalkCongr (.of_eq ha.symm)).hom ≫ k.stalkMap a))

def evaluation : V.presheaf.stalk (l a) →+* Y.functionField :=
  (componentField k ha).symm.toRingHom.comp (pointPull l rfl)

include ha in
omit [IsOpenImmersion k] in
theorem base_image [AlgebraicGeometry.IsIntegral X] (f : Y ⟶ X) [AlgebraicGeometry.Surjective f]
    (q : V ⟶ X) (sq : k ≫ f = l ≫ q) :
    q (l a) = genericPoint X := by
  rw [← Scheme.Hom.comp_apply, ← sq, Scheme.Hom.comp_apply, ha, generic_image]

theorem base_evaluation [AlgebraicGeometry.IsIntegral X] (f : Y ⟶ X)
    [AlgebraicGeometry.Surjective f] (q : V ⟶ X) (sq : k ≫ f = l ≫ q)
    (b : X.functionField) :
    evaluation k l ha (pointPull q (base_image k l ha f q sq) b) = genericPull f b := by
  apply (componentField k ha).injective
  change componentField k ha ((componentField k ha).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  exact (point_square k f l q sq ha (generic_image f) rfl _ b).symm

variable (e : Y ⟶ Y) [AlgebraicGeometry.Surjective e] (j : V ⟶ V) (m : A ⟶ A)
    (ek : k ≫ e = m ≫ k) (ej : l ≫ j = m ≫ l)

include ek ha in
theorem fixed_generic : m a = a :=
  k.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, ← ek, Scheme.Hom.comp_apply, ha, generic_image])

include ek ej ha in
theorem fixed_component : j (l a) = l a := by
  rw [← Scheme.Hom.comp_apply, ej, Scheme.Hom.comp_apply, fixed_generic k ha e m ek]

include ek ej in
theorem move_evaluation (b : V.presheaf.stalk (l a)) :
    genericPull e (evaluation k l ha b) =
      evaluation k l ha (pointPull j (fixed_component k l ha e j m ek ej) b) := by
  have hm := fixed_generic k ha e m ek
  have eq (c) : pointPull k ha (genericPull e c) = pointPull m hm (pointPull k ha c) :=
    point_square k e m k ek ha (generic_image e) hm ha c
  have ev (z) : pointPull k ha (evaluation k l ha z) = pointPull l rfl z :=
    (componentField k ha).apply_symm_apply _
  apply (componentField k ha).injective
  change pointPull k ha (genericPull e _) = pointPull k ha (evaluation k l ha _)
  rw [eq, ev, ev]
  exact (point_square l j m l ej rfl (fixed_component k l ha e j m ek ej) hm rfl b).symm

end Liu1912.Cartan
