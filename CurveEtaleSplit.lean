module

public import CurveEtaleChoice

/-! The chosen lift splits the diagram cover after arbitrary base change.
The component indexed by one is the chosen section, and translating
the second projection by h sends the g-component to the h*g-component. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CurveSpec Quadratic

variable {W X Z : Scheme.{0}} (p : Z ⟶ X) {Δ : Type} [Group Δ] (σ : Δ →* Aut Z)
    (deck : ∀ g, (σ g).asIso.hom ≫ p = p)
    (q : W ⟶ X) (a : W ⟶ Z) (over : a ≫ p = q)

/-- The graph of the translate of the prescribed lift. -/
def deckSheet (g : Δ) : W ⟶ pullback q p :=
  pullback.lift (𝟙 W) (a ≫ (σ g).asIso.hom) (by rw [Category.id_comp, Category.assoc, deck, over])

theorem deckSheet_fst (g : Δ) :
    deckSheet p σ deck q a over g ≫ pullback.fst q p = 𝟙 _ :=
  pullback.lift_fst ..

theorem deckSheet_snd (g : Δ) :
    deckSheet p σ deck q a over g ≫ pullback.snd q p = a ≫ (σ g).asIso.hom :=
  pullback.lift_snd ..

theorem deckSheet_one :
    deckSheet p σ deck q a over 1 ≫ pullback.snd q p = a := by
  rw [deckSheet_snd, map_one]
  exact Category.comp_id _

theorem deckSheet_mul (g h : Δ) :
    deckSheet p σ deck q a over (h * g) ≫ pullback.snd q p =
      deckSheet p σ deck q a over g ≫ pullback.snd q p ≫ (σ h).asIso.hom := by
  rw [← Category.assoc, deckSheet_snd, deckSheet_snd, map_mul, Aut.mul_asIso, Category.assoc]
  rfl

/-- Pulling back the torsor graph along any lift gives the full
scheme-theoretic decomposition, with no finiteness condition on Δ. -/
theorem deckSheet_isIso
    (graph : IsIso (Sigma.desc (f := fun _ : Δ => Z) (deckGraph p σ deck))) :
    IsIso (Sigma.desc (f := fun _ : Δ => W) (deckSheet p σ deck q a over)) := by
  let m := pullback.map q p p p a (𝟙 Z) (𝟙 X) (by simp [over]) (by simp)
  have right : IsPullback (pullback.fst q p) m a (pullback.fst p p) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback p p)
    · simpa [m, pullback.map, over] using (IsPullback.of_hasPullback q p)
    · simp [m, pullback.map]
  have pb (g : Δ) : IsPullback (deckSheet p σ deck q a over g) a m (deckGraph p σ deck g) := by
    refine IsPullback.of_right ?_ ?_ right
    · rw [deckSheet_fst, deckGraph_fst]
      exact IsPullback.id_horiz a
    · apply pullback.hom_ext <;> simp [m, pullback.map, deckSheet, deckGraph]
  have op (g : Δ) : IsOpenImmersion (deckSheet p σ deck q a over g) := by
    apply MorphismProperty.of_isPullback (pb g).flip
    rw [← Sigma.ι_comp_desc (f := fun _ : Δ => Z) (deckGraph p σ deck) g]
    infer_instance
  have disj : Pairwise (Function.onFun Disjoint
      (fun g => Set.range (deckSheet p σ deck q a over g))) := by
    intro g h ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, rfl⟩ ⟨v, e⟩
    apply ne
    apply congrArg (fun t : Σ _ : Δ, Z => t.1) (a₁ := ⟨g, a u⟩) (a₂ := ⟨h, a v⟩)
    apply (sigmaι_eq_iff (fun _ : Δ => Z) g h (a u) (a v)).mp
    apply (Sigma.desc (f := fun _ : Δ => Z) (deckGraph p σ deck)).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, ← Scheme.Hom.comp_apply, ← (pb g).w,
      ← Scheme.Hom.comp_apply (Sigma.ι _ h), Sigma.ι_comp_desc, ← Scheme.Hom.comp_apply a, ← (pb h).w,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
  have := isOpenImmersion_sigmaDesc (fun _ : Δ => W) (deckSheet p σ deck q a over) disj
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, hs⟩ := (Sigma.desc (f := fun _ : Δ => Z) (deckGraph p σ deck)).surjective (m x)
  obtain ⟨⟨g, z⟩, rfl⟩ := (sigmaMk (fun _ : Δ => Z)).surjective s
  rw [sigmaMk_mk, ← Scheme.Hom.comp_apply, Sigma.ι_comp_desc] at hs
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback (pb g) x z hs.symm
  exact ⟨Sigma.ι (fun _ : Δ => W) g w, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hw]⟩

variable {p} {π : X ⟶ Spec (.of ℂ)} {x : X} {z : Z} {hz : p z = x}
    {d : completedAt x ≃+* O} {dz : completedAt z ≃+* O}

theorem EtaleChoice.split [LocallyOfFiniteType π] [Etale p]
    (tor : ∀ z : Z, IsClosed {p z} → ∀ w : Z, p w = p z → ∃! g : Δ, (σ g).asIso.hom z = w)
    (A : EtaleChoice π p hz d dz) :
    IsIso (Sigma.desc (f := fun _ : Δ => space O)
      (deckSheet p σ deck (formalDisc d) (formalDisc dz) A.over)) :=
  deckSheet_isIso p σ deck _ _ A.over (deckGraph_isIso p σ deck π tor)

end Liu1912.CurveScheme
