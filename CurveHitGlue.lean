module

public import CurveHitComponentEquiv

/-! Glue in the structure sheaf of Z. No component of the preimage
of an affine open is selected, and no irreducibility of Z is used. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Hit
open AlgebraicGeometry CategoryTheory CurveScheme TopologicalSpace DifferentialAtlas

variable {X Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {d : Z ⟶ X} {n : ℕ}
    {U W S T : X.Opens} {V Δ : Type} [AddCommGroup V] [Module ℂ V] [Group Δ]
    {σ : Δ →* Aut Z} {deck : ∀ g, (σ g).asIso.hom ≫ d = d}
    {δ : Δ →* (V ≃ₗ[ℂ] V)} {F G : DifferentialAtlas π}

theorem write_restrict {v : DifferentialFrame π U} {w : DifferentialFrame π W}
    {e : S ≤ U} {f : S ≤ W} {a b : Γ(Z, d ⁻¹ᵁ S)}
    (h : writeLine π d n e v a = writeLine π d n f w b) (k : T ≤ S) :
    writeLine π d n (k.trans e) v (res (d.preimage_mono k) a) =
      writeLine π d n (k.trans f) w (res (d.preimage_mono k) b) := by
  rw [← restrict_write π d n e k, ← restrict_write π d n f k, h]

theorem Component.agree (c : Component δ π d σ deck F n) (l : Module.Dual ℂ V)
    (x y : ClosedPoint X) (S : X.Opens) (hS : IsAffineOpen S)
    (e : S ≤ F.U x) (f : S ≤ F.U y) :
    writeLine π d n e (F.frame x) (res (d.preimage_mono e) (c.coeff x l)) =
      writeLine π d n f (F.frame y) (res (d.preimage_mono f) (c.coeff y l)) := by
  obtain ⟨u, hu, -⟩ := ratio_on (F.frame x) (F.frame y) e f hS
  exact (write_iff d n _ _ e f hS u hu _ _).mpr (c.weight x y S hS e f u hu l)

variable (F d) [CompactSpace X]

theorem preimage_cover (W : X.Opens) :
    d ⁻¹ᵁ W ≤ ⨆ x : ClosedPoint X, d ⁻¹ᵁ (F.U x ⊓ W) := by
  intro z hz
  obtain ⟨x, hx⟩ := Opens.mem_iSup.mp (F.cover W (show d z ∈ W from hz))
  exact Opens.mem_iSup.mpr ⟨x, hx⟩

theorem aux_ext {a b : Γ(Z, d ⁻¹ᵁ W)}
    (h : ∀ x : ClosedPoint X,
      res (d.preimage_mono (inf_le_right (a := F.U x))) a =
        res (d.preimage_mono (inf_le_right (a := F.U x))) b) : a = b := by
  exact Z.sheaf.eq_of_locally_eq' (fun x => d ⁻¹ᵁ (F.U x ⊓ W)) (d ⁻¹ᵁ W)
    (fun _ => homOfLE (d.preimage_mono inf_le_right)) (preimage_cover d F W) a b h

variable [X.IsSeparated]

theorem write_ext (v : DifferentialFrame π U) (w : DifferentialFrame π W)
    (e : S ≤ U) (f : S ≤ W) (hS : IsAffineOpen S) (a b : Γ(Z, d ⁻¹ᵁ S))
    (h : ∀ (x : ClosedPoint X) (T : X.Opens), IsAffineOpen T → ∀ (_ : T ≤ F.U x) (k : T ≤ S),
      writeLine π d n (k.trans e) v (res (d.preimage_mono k) a) =
      writeLine π d n (k.trans f) w (res (d.preimage_mono k) b)) :
    writeLine π d n e v a = writeLine π d n f w b := by
  obtain ⟨c, hc⟩ := (write_bijective d n v e hS).surjective (writeLine π d n f w b)
  suffices a = c by rw [this, hc]
  apply aux_ext d F
  intro x
  apply (write_bijective d n v (inf_le_right.trans e) ((F.affine x).inf hS)).injective
  exact (h x _ ((F.affine x).inf hS) inf_le_left inf_le_right).trans
    (write_restrict hc (inf_le_right (a := F.U x))).symm

variable {F d}

def Matches (c : Component δ π d σ deck F n) (v : DifferentialFrame π W)
    (l : Module.Dual ℂ V) (b : Γ(Z, d ⁻¹ᵁ W)) : Prop :=
  ∀ (x : ClosedPoint X) (S : X.Opens), IsAffineOpen S → ∀ (e : S ≤ F.U x) (f : S ≤ W),
    writeLine π d n e (F.frame x) (res (d.preimage_mono e) (c.coeff x l)) =
      writeLine π d n f v (res (d.preimage_mono f) b)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem Component.on_frame (c : Component δ π d σ deck F n)
    (v : DifferentialFrame π W) (hW : IsAffineOpen W) (l : Module.Dual ℂ V) :
    ∃! b, Matches c v l b := by
  let U := fun x => F.U x ⊓ W
  have aff (x) : IsAffineOpen (U x) := (F.affine x).inf hW
  have aux (x) : ∃ a : Γ(Z, d ⁻¹ᵁ U x), writeLine π d n inf_le_right v a =
      writeLine π d n inf_le_left (F.frame x)
        (res (d.preimage_mono inf_le_left) (c.coeff x l)) :=
    (write_bijective d n v inf_le_right (aff x)).surjective _
  choose a ha using aux
  have glue : TopCat.Presheaf.IsCompatible Z.presheaf (fun x => d ⁻¹ᵁ U x) a := by
    intro x y
    apply (write_bijective d n v (inf_le_left.trans inf_le_right)
      ((aff x).inf (aff y))).injective
    have hx := write_restrict (ha x) (inf_le_left (b := U y))
    have hy := write_restrict (ha y) (inf_le_right (a := U x))
    rw [res_res] at hx hy
    exact hx.trans ((c.agree l x y _ ((aff x).inf (aff y))
      (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans hy.symm)
  obtain ⟨b, hb, -⟩ := Z.sheaf.existsUnique_gluing' (fun x => d ⁻¹ᵁ U x) (d ⁻¹ᵁ W)
    (fun _ => homOfLE (d.preimage_mono inf_le_right)) (preimage_cover d F W) a glue
  have hs : Matches c v l b := by
    intro x S _ e f
    have he : res (d.preimage_mono (inf_le_right (a := F.U x))) b = a x := hb x
    have hh := ha x
    rw [← he] at hh
    have h := write_restrict hh (le_inf e f)
    rw [res_res, res_res] at h
    exact h.symm
  refine ⟨b, hs, fun b' hb' => ?_⟩
  apply aux_ext d F
  intro x
  apply (write_bijective d n v inf_le_right (aff x)).injective
  exact (hb' x _ (aff x) inf_le_left inf_le_right).symm.trans
    (hs x _ (aff x) inf_le_left inf_le_right)

end Liu1912.Cartan.Based.Hit
