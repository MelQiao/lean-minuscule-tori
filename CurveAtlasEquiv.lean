module

public import CurveDifferentials
public import CurveFrameRestriction

/-! Independence of the space of regular differentials from the affine
atlas. Compare actual differential classes on every common open, glue
coefficients in the structure sheaf, and use uniqueness for linearity. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.DifferentialAtlas
open AlgebraicGeometry CategoryTheory CurveScheme TopologicalSpace KaehlerDifferential
open Function

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {U V S T : X.Opens}
abbrev ClosedPoint (X : Scheme.{0}) := {x : X // IsClosed {x}}

abbrev res (e : S ≤ U) := X.presheaf.map (homOfLE e).op

theorem res_res (f : T ≤ S) (e : S ≤ U) (a : Γ(X, U)) :
    res f (res e a) = res (f.trans e) a := by
  unfold res
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

def read (v : DifferentialFrame π U) (e : S ≤ U) (a : Γ(X, S)) :
    letI := (constants π S).toAlgebra
    Ω[Γ(X, S)⁄ℂ] :=
  letI := (constants π S).toAlgebra
  a • D ℂ Γ(X, S) (res e v.z)

theorem read_bijective (v : DifferentialFrame π U) (e : S ≤ U) (hS : IsAffineOpen S) :
    Bijective (read v e) := by
  let _ := (constants π S).toAlgebra
  obtain ⟨b, hb⟩ := v.basis S e hS
  have he : read v e = ⇑b := by
    funext a
    unfold read res
    rw [← hb, ← map_smul, smul_eq_mul, mul_one]
  rw [he]
  exact b.bijective

set_option backward.isDefEq.respectTransparency false in
theorem read_restrict {v : DifferentialFrame π U} {w : DifferentialFrame π V}
    {e : S ≤ U} {f : S ≤ V} {a b : Γ(X, S)}
    (h : read v e a = read w f b) (k : T ≤ S) :
    read v (k.trans e) (res k a) = read w (k.trans f) (res k b) := by
  let _ := (constants π S).toAlgebra
  let _ := (constants π T).toAlgebra
  let _ := (res k).hom.toAlgebra
  have := restriction_tower π k
  have hh := congrArg (KaehlerDifferential.map ℂ ℂ Γ(X, S) Γ(X, T)) h
  unfold read at hh ⊢
  simp only [map_smul, KaehlerDifferential.map_D] at hh
  rw [← IsScalarTower.algebraMap_smul Γ(X, T) a, ← IsScalarTower.algebraMap_smul Γ(X, T) b] at hh
  rw [← res_res k e, ← res_res k f]
  exact hh

variable (F G : DifferentialAtlas π)

def compatible (a : F.Sections) (b : G.Sections) : Prop :=
  ∀ (x y : ClosedPoint X) (W : X.Opens) (e : W ≤ F.U x) (f : W ≤ G.U y),
    read (F.frame x) e (res e (a x)) = read (G.frame y) f (res f (b y))

theorem compatible_of_agree {a : F.Sections} (h : F.agree a) : F.compatible F a a := by
  intro x y W e f
  have he : read (F.frame x) (inf_le_left (b := F.U y)) (res inf_le_left (a x)) =
      read (F.frame y) inf_le_right (res inf_le_right (a y)) := h x y
  have hs := read_restrict he (le_inf e f)
  rw [res_res, res_res] at hs
  exact hs

theorem cover [CompactSpace X] (W : X.Opens) : W ≤ ⨆ x : ClosedPoint X, F.U x ⊓ W := by
  intro x hx
  obtain ⟨y, hy, hcy⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty x).closure
  exact Opens.mem_iSup.mpr ⟨⟨y, hcy⟩,
    (specializes_iff_mem_closure.mpr hy).mem_open (F.U ⟨y, hcy⟩).isOpen (F.mem ⟨y, hcy⟩), hx⟩

variable [X.IsSeparated] [CompactSpace X]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem section_on_frame (v : DifferentialFrame π V) (hV : IsAffineOpen V)
    {a : F.Sections} (ha : F.agree a) :
    ∃ b : Γ(X, V), ∀ (x : ClosedPoint X) (S : X.Opens) (e : S ≤ F.U x) (f : S ≤ V),
      read (F.frame x) e (res e (a x)) = read v f (res f b) := by
  let W := fun x => F.U x ⊓ V
  have aff (x) : IsAffineOpen (W x) := (F.affine x).inf hV
  have aux (x) : ∃ c : Γ(X, W x), read v inf_le_right c =
      read (F.frame x) inf_le_left (res inf_le_left (a x)) :=
    (read_bijective v inf_le_right (aff x)).surjective _
  choose c hc using aux
  have glue : TopCat.Presheaf.IsCompatible X.presheaf W c := by
    intro x y
    apply (read_bijective v (inf_le_left.trans inf_le_right) ((aff x).inf (aff y))).injective
    have hx := read_restrict (hc x) (inf_le_left (b := W y))
    have hy := read_restrict (hc y) (inf_le_right (a := W x))
    rw [res_res] at hx hy
    exact hx.trans ((F.compatible_of_agree ha x y _
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans hy.symm)
  obtain ⟨b, hb, -⟩ := X.sheaf.existsUnique_gluing' W V (fun _ => homOfLE inf_le_right)
    (F.cover V) c glue
  refine ⟨b, ?_⟩
  intro x S e f
  have he : read v (inf_le_right (a := F.U x)) (res inf_le_right b) =
      read (F.frame x) inf_le_left (res inf_le_left (a x)) := by
    have he' : res (inf_le_right (a := F.U x)) b = c x := hb x
    rw [he']
    exact hc x
  have h := read_restrict he (le_inf e f)
  rw [res_res, res_res] at h
  exact h.symm

theorem read_ext (v : DifferentialFrame π U) (w : DifferentialFrame π V)
    (e : S ≤ U) (f : S ≤ V) (hS : IsAffineOpen S) (a b : Γ(X, S))
    (h : ∀ (x : ClosedPoint X) (T : X.Opens) (_ : T ≤ F.U x) (k : T ≤ S),
      read v (k.trans e) (res k a) = read w (k.trans f) (res k b)) :
    read v e a = read w f b := by
  obtain ⟨c, hc⟩ := (read_bijective v e hS).surjective (read w f b)
  suffices a = c by rw [this, hc]
  apply X.sheaf.eq_of_locally_eq' (fun x => F.U x ⊓ S) S
    (fun _ => homOfLE inf_le_right) (F.cover S)
  intro x
  apply (read_bijective v (inf_le_right.trans e) ((F.affine x).inf hS)).injective
  exact (h x _ inf_le_left inf_le_right).trans
    (read_restrict hc (inf_le_right (a := F.U x))).symm

variable {F G} {a : F.Sections} {b c : G.Sections}

theorem compatible.agree (h : F.compatible G a b) : G.agree b := by
  intro y z
  apply F.read_ext (G.frame y) (G.frame z) inf_le_left inf_le_right
    ((G.affine y).inf (G.affine z))
  intro x T k l
  rw [res_res, res_res]
  exact (h x y _ k (l.trans inf_le_left)).symm.trans (h x z _ k (l.trans inf_le_right))

theorem compatible.unique (h : F.compatible G a b) (h' : F.compatible G a c) : b = c := by
  funext y
  apply X.sheaf.eq_of_locally_eq' (fun x => F.U x ⊓ G.U y) (G.U y)
    (fun _ => homOfLE inf_le_right) (F.cover (G.U y))
  intro x
  apply (read_bijective (G.frame y) inf_le_right ((F.affine x).inf (G.affine y))).injective
  exact (h x y _ inf_le_left inf_le_right).symm.trans (h' x y _ inf_le_left inf_le_right)

omit [X.IsSeparated] [CompactSpace X] in
theorem compatible.symm (h : F.compatible G a b) : G.compatible F b a := by
  intro y x S f e
  exact (h x y S e f).symm

variable (F G)

theorem exists_compatible (a : F.forms) : ∃ b : G.forms, F.compatible G a.val b.val := by
  choose b hb using fun y => F.section_on_frame (G.frame y) (G.affine y) a.property
  have h : F.compatible G a.val b := fun x y => hb y x
  exact ⟨⟨b, h.agree⟩, h⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
def formsEquiv :
    letI : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, F.U x) :=
      fun x => (constants π (F.U x)).toAlgebra
    letI : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, G.U x) :=
      fun x => (constants π (G.U x)).toAlgebra
    F.forms ≃ₗ[ℂ] G.forms := by
  let _ : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  let _ : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, G.U x) :=
    fun x => (constants π (G.U x)).toAlgebra
  choose f hf using F.exists_compatible G
  choose g hg using G.exists_compatible F
  refine
    { toFun := f
      invFun := g
      left_inv := fun a => Subtype.ext ((hg (f a)).unique (hf a).symm)
      right_inv := fun b => Subtype.ext ((hf (g b)).unique (hg b).symm)
      map_add' := ?_
      map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    apply (hf (a + b)).unique
    intro x y S e d
    change read _ e (res e ((a.val + b.val) x)) =
      read _ d (res d (((f a).val + (f b).val) y))
    have ha := hf a x y S e d
    have hb := hf b x y S e d
    unfold read res at ha hb ⊢
    simp only [Pi.add_apply, map_add, add_smul, ha, hb]
  · intro z a
    apply Subtype.ext
    apply (hf (z • a)).unique
    intro x y S e d
    change read _ e (res e ((z • a.val) x)) =
      read _ d (res d ((z • (f a).val) y))
    have ha := hf a x y S e d
    unfold read res at ha ⊢
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul,
      restrict_constants, mul_smul, ha]

theorem genus_eq : F.genus = G.genus := by
  let _ : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, F.U x) :=
    fun x => (constants π (F.U x)).toAlgebra
  let _ : ∀ x : ClosedPoint X, Algebra ℂ Γ(X, G.U x) :=
    fun x => (constants π (G.U x)).toAlgebra
  exact (F.formsEquiv G).finrank_eq

theorem genus_ge_two (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus) : 2 ≤ F.genus := by
  obtain ⟨A, hA⟩ := hg
  rw [F.genus_eq A]
  exact hA

omit [X.IsSeparated] [CompactSpace X] in
theorem genus_ge_two_of_proper [IsProper π]
    (hg : ∃ A : DifferentialAtlas π, 2 ≤ A.genus) : 2 ≤ F.genus := by
  have : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have := compactSpace_of_universallyClosed π
  exact F.genus_ge_two hg

end Liu1912.Cartan.Based.DifferentialAtlas
