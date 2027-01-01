module

public import CurveDenseModel
public import CurveDenseDimension

/-! Restrict a possibly disconnected regular cover to one component.
The restricted group is its setwise stabilizer, with no normality assumption. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {X Y V Z : Scheme.{0}} {G : Type} [Group G]

theorem component_isOpen {T : Type} [TopologicalSpace T] [NoetherianSpace T] (a : T) :
    IsOpen (connectedComponent a) := by
  let F := {s | s ∈ irreducibleComponents T ∧ s ⊆ (connectedComponent a)ᶜ}
  have e : (connectedComponent a)ᶜ = ⋃ s ∈ F, s := by
    ext x
    constructor
    · intro hx
      have hr := irreducibleComponent_mem_irreducibleComponents x
      refine Set.mem_iUnion₂.mpr ⟨irreducibleComponent x, ⟨hr, ?_⟩, mem_irreducibleComponent⟩
      intro z hz hza
      exact hx ((connectedComponent_eq hza).symm ▸
        hr.1.isConnected.subset_connectedComponent hz mem_irreducibleComponent)
    · intro h
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp h
      exact hs.2 hxs
  rw [← isClosed_compl_iff, e]
  have hfin : F.Finite := NoetherianSpace.finite_irreducibleComponents.sep _
  exact hfin.isClosed_biUnion fun s hs => isClosed_of_mem_irreducibleComponents s hs.1

def openStabilizer (τ : G →* Aut V) (A : V.Opens) : Subgroup G where
  carrier := {g | ∀ v : V, (τ g).asIso.hom v ∈ A ↔ v ∈ A}
  one_mem' := by
    intro v
    rw [map_one]
    rfl
  mul_mem' {g k} hg hk := by
    intro v
    rw [map_mul]
    exact (hg _).trans (hk v)
  inv_mem' {g} hg := by
    intro v
    rw [map_inv]
    have e := hg ((τ g).asIso.inv v)
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id] at e
    exact e.symm

variable (τ : G →* Aut V) (A : V.Opens)

theorem mem_openStabilizer_of_move (hc : _root_.IsConnected (A : Set V))
    (ha : IsClosed (A : Set V)) {v w : V} (hv : v ∈ A) (hw : w ∈ A)
    {g : G} (e : (τ g).asIso.hom v = w) : g ∈ openStabilizer τ A := by
  have hA : IsClopen (A : Set V) := ⟨ha, A.isOpen⟩
  have h : (τ g).asIso.hom '' (A : Set V) ⊆ A :=
    (hc.image _ (τ g).asIso.hom.continuous.continuousOn).isPreconnected.subset_isClopen hA
      ⟨w, ⟨v, hv, e⟩, hw⟩
  have h' : (τ g).asIso.inv '' (A : Set V) ⊆ A := by
    apply (hc.image _ (τ g).asIso.inv.continuous.continuousOn).isPreconnected.subset_isClopen hA
    exact ⟨v, ⟨w, hw, by rw [← e, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl⟩, hv⟩
  intro u
  exact ⟨fun hu => h' ⟨_, hu, by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl⟩,
    fun hu => h ⟨_, hu, rfl⟩⟩

theorem restrict_deck :
    ∃ μ : openStabilizer τ A →* Aut A.toScheme,
      ∀ g, (μ g).asIso.hom ≫ A.ι = A.ι ≫ (τ g.val).asIso.hom := by
  have sub (g : openStabilizer τ A) :
      Set.range (A.ι ≫ (τ g.val).asIso.hom) ⊆ Set.range A.ι := by
    rw [A.range_ι]
    rintro _ ⟨v, rfl⟩
    exact (g.property _).mpr v.property
  let k (g : openStabilizer τ A) := IsOpenImmersion.lift A.ι _ (sub g)
  have hk (g) : k g ≫ A.ι = A.ι ≫ (τ g.val).asIso.hom := IsOpenImmersion.lift_fac _ _ _
  have h₁ : k 1 = 𝟙 A.toScheme := by
    rw [← cancel_mono A.ι, hk, Subgroup.coe_one, map_one, Category.id_comp]
    exact Category.comp_id _
  have h₂ (g h) : k (g * h) = k h ≫ k g := by
    rw [← cancel_mono A.ι, hk, Subgroup.coe_mul, map_mul, Aut.mul_asIso, Iso.trans_hom,
      Category.assoc, hk, ← Category.assoc (k h), hk, Category.assoc]
  let d (g : openStabilizer τ A) : Aut A.toScheme := .of {
    hom := k g
    inv := k g⁻¹
    hom_inv_id := by rw [← h₂, inv_mul_cancel, h₁]
    inv_hom_id := by rw [← h₂, mul_inv_cancel, h₁] }
  exact ⟨⟨⟨d, Aut.ext (Iso.ext h₁)⟩, fun g h => Aut.ext (Iso.ext (h₂ g h))⟩, hk⟩

variable {U : X.Opens} (p : V ⟶ U.toScheme)
  (hτ : ∀ g, (τ g).asIso.hom ≫ p = p)
  (tor : ∀ y : V, IsClosed {p y} → ∀ z : V, p z = p y → ∃! g, (τ g).asIso.hom y = z)
  (hc : _root_.IsConnected (A : Set V)) (ha : IsClosed (A : Set V))

include hτ tor hc ha in
theorem component_torsor :
    ∃ μ : openStabilizer τ A →* Aut A.toScheme,
      (∀ g, (μ g).asIso.hom ≫ A.ι = A.ι ≫ (τ g.val).asIso.hom) ∧
      (∀ g, (μ g).asIso.hom ≫ (A.ι ≫ p) = A.ι ≫ p) ∧
      ∀ y : A, IsClosed {(A.ι ≫ p) y} → ∀ z : A, (A.ι ≫ p) z = (A.ι ≫ p) y →
        ∃! g, (μ g).asIso.hom y = z := by
  obtain ⟨μ, hμ⟩ := restrict_deck τ A
  refine ⟨μ, hμ, fun g => ?_, fun y hy z hz => ?_⟩
  · rw [← Category.assoc, hμ, Category.assoc, hτ]
  have e (g : openStabilizer τ A) : (μ g).asIso.hom y = z ↔
      (τ g.val).asIso.hom (A.ι y) = A.ι z := by
    have eq : A.ι ((μ g).asIso.hom y) = (τ g.val).asIso.hom (A.ι y) :=
      congrArg (fun l : A.toScheme ⟶ V => l y) (hμ g)
    exact ⟨fun h => eq.symm.trans (congrArg A.ι h),
      fun h => A.ι.isOpenEmbedding.injective (eq.trans h)⟩
  obtain ⟨g, hg, hu⟩ := tor (A.ι y) hy (A.ι z) hz
  let k : openStabilizer τ A :=
    ⟨g, mem_openStabilizer_of_move τ A hc ha y.property z.property hg⟩
  exact ⟨k, (e k).mpr hg, fun l hl => Subtype.ext (hu _ ((e l).mp hl))⟩

end Liu1912.CurveScheme
