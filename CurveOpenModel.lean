module

public import CurveConnected
public import CurveProjective
public import CurveCover

/-! Smooth proper models of connected étale Galois covers.
The group acts on the model as in the stabilizer statement of Lemma 19.4.
The free action is used only over the regular open. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory TopologicalSpace Quadratic

variable {X Y : Scheme.{0}} {G : Type} [Group G] (f : Y ⟶ X) (ρ : G →* Aut Y) (U : X.Opens)

/-- The regular part of the smooth projective model (Construction 19.3(1)).
Connectedness is the input from Lemma 19.4(2). -/
structure RegularPart : Prop where
  dense : Dense (f ⁻¹ᵁ U : Set Y)
  connected : _root_.IsConnected (f ⁻¹ᵁ U : Set Y)
  covers : ∀ x ∈ U, ∃ y : Y, f y = x
  etale : Etale (f ∣_ U)
  orbit : ∀ y : Y, f y ∈ U → IsClosed {f y} →
    ∀ z : Y, f z = f y → ∃! g : G, (ρ g).asIso.hom y = z

variable {f ρ U} (reg : RegularPart f ρ U)

include reg in
theorem RegularPart.connected_model : ConnectedSpace Y := by
  rw [connectedSpace_iff_univ, ← reg.dense.closure_eq]
  exact reg.connected.closure

include reg in
theorem RegularPart.dominant [IrreducibleSpace X] : IsDominant f := by
  rw [isDominant_iff]
  obtain ⟨y, hy⟩ := reg.connected.nonempty
  exact (U.isOpen.dense ⟨f y, hy⟩).mono (fun x hx => reg.covers x hx)

include reg in
set_option backward.isDefEq.respectTransparency false in
theorem RegularPart.affine_orbit : EtaleOrbit f ρ := by
  obtain ⟨y, hy⟩ := reg.connected.nonempty
  obtain ⟨V, hV, hv, hle⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := f y) hy
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    apply SetLike.coe_injective
    apply Set.image_preimage_eq_of_subset
    rw [U.range_ι]
    exact hle
  have := reg.etale
  have h : Etale (f ∣_ U ∣_ (U.ι ⁻¹ᵁ V)) := inferInstance
  have et : Etale (f ∣_ V) :=
    (MorphismProperty.arrow_mk_iso_iff (P := @Etale)
      (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V) ≪≫ morphismRestrictEq f he)).mp h
  exact ⟨V, hV, ⟨⟨f y, hv⟩⟩, et, fun z hz => reg.orbit z (hle hz)⟩

variable (π : X ⟶ Spec (.of ℂ)) [Smooth π] [IsProper π] [ConnectedSpace X]
  [Smooth (f ≫ π)] [IsProper (f ≫ π)]
  (hdim : topologicalKrullDim X = 1) (hdimY : topologicalKrullDim Y ≤ 1)

include π hdim hdimY reg in
theorem RegularPart.curves :
    AlgebraicGeometry.IsIntegral X ∧ AlgebraicGeometry.IsIntegral Y ∧
      AlgebraicGeometry.IsFinite f ∧ AlgebraicGeometry.Surjective f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (f ≫ π)).mp inferInstance
  have := reg.connected_model
  have hi := integral_of_smooth_connected π hdim.le
  have hj := integral_of_smooth_connected (f ≫ π) hdimY
  have := reg.dominant
  exact ⟨hi, hj, finite_surjective_of_dominant π f hdim hdimY⟩

include π hdim in
theorem exists_parameter (x : X) (hx : IsClosed {x}) :
    ∃ t : completedAt x, Irreducible t := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have := integral_of_smooth_connected π hdim.le
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  obtain ⟨d, _⟩ := stalk_disc π hU hdim (smooth_normal π hdim.le) ⟨x, hu⟩ hx
  exact ⟨d.symm PowerSeries.X, PowerSeries.irreducible_X.map d.symm⟩

include π hdim in
/-- A local parameter chosen in the noncompleted local ring is allowed too. -/
theorem parameter_of_stalk (x : X) (hx : IsClosed {x}) (t : X.presheaf.stalk x)
    (ht : Ideal.span {t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    Irreducible (algebraMap (X.presheaf.stalk x) (completedAt x) t) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace π).mp inferInstance
  have := integral_of_smooth_connected π hdim.le
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  obtain ⟨d, _⟩ := stalk_disc π hU hdim (smooth_normal π hdim.le) ⟨x, hu⟩ hx
  rw [← MulEquiv.irreducible_iff d]
  let m := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  have h := (congrArg (Ideal.map (Curve.chartMap m d)) ht).trans (Curve.ideal_chart m d)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_span_singleton] at h
  exact h.symm.irreducible PowerSeries.irreducible_X

variable [Finite G] (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  {x : X} (hx : IsClosed {x}) (y : Y) (hy : f y = x)
  (t : completedAt x) (ht : Irreducible t)

include hdim hdimY hf hx hy ht reg in
/-- Starting with the connected étale part of the smooth proper model and
a stabilizer of order two, the pullback on the completed local rings is the
square map in compatible complex coordinates. The closed point x is arbitrary. -/
theorem RegularPart.square (s : G) (hs : s ≠ 1)
    (h : ∀ g, (ρ g).asIso.hom y = y ↔ g = 1 ∨ g = s) :
    ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O) (u : completedAt y),
      ComplexDisc π x d ∧ ComplexDisc (f ≫ π) y dc ∧ d t = PowerSeries.X ∧
      dc u = PowerSeries.X ∧ Irreducible u ∧ completedPull f hy t = u ^ 2 ∧
      completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) u = -u ∧
      (∀ a, dc (completedPull f hy a) = discBaseChange (d a)) ∧
      (∀ z, dc (completedPull (ρ s).asIso.hom ((h s).mpr (.inr rfl)) z) = discTwist (dc z)) ∧
      ∀ w : completedAt y, completedPull f hy t = w ^ 2 → w = u ∨ w = -u := by
  subst x
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  obtain ⟨d, hd, hd', _, ram⟩ :=
    geometric_parameters π f hdim ρ hf reg.affine_orbit y hx t ht
  obtain ⟨dc, u, hc, hu, hx', e, a, un⟩ := ram s hs h
  rw [completedPull_rfl]
  exact ⟨d, dc, u, hd, hc.above, hd', hx', hu, e, a, hc.pull, hc.inertia, un⟩

include hdim hdimY hf hx hy ht reg in
theorem RegularPart.ordinary (h : ∀ g, (ρ g).asIso.hom y = y → g = 1) :
    ∃ (d : completedAt x ≃+* O) (dc : completedAt y ≃+* O),
      ComplexDisc π x d ∧ ComplexDisc (f ≫ π) y dc ∧ d t = PowerSeries.X ∧
      Irreducible (completedPull f hy t) ∧ dc (completedPull f hy t) = PowerSeries.X ∧
      ∀ a, dc (completedPull f hy a) = d a := by
  subst x
  obtain ⟨_, _, _, _⟩ := reg.curves π hdim hdimY
  obtain ⟨d, hd, hd', unr, _⟩ :=
    geometric_parameters π f hdim ρ hf reg.affine_orbit y hx t ht
  obtain ⟨dc, hc, hu, e⟩ := unr h
  rw [completedPull_rfl]
  exact ⟨d, dc, hd, hc.above, hd', hu, e, hc.pull⟩

end Liu1912.CurveScheme
