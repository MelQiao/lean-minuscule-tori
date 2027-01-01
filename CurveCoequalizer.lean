module

public import CurveQuotientDesc

/-! The actual coequalizer in schemes and its comparison with any
other presentation of the quotient over X. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveQuotient.Coequalizer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Liu1912.CurveQuotient

variable {X Y : Scheme.{0}} {G : Type} [Group G] (ρ : G →* Aut Y)
  (f : Y ⟶ X) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f)
  (I : Type) [MulAction G I] [Finite G] [Finite I] [IsAffineHom f]

abbrev copies (J : Type) (S : Scheme.{0}) := ∐ fun _ : J => S
abbrev inc {J : Type} (S : Scheme.{0}) (j : J) : S ⟶ copies J S := Sigma.ι (fun _ : J => S) j

def action : copies (G × I) Y ⟶ copies I Y :=
  Sigma.desc (f := fun _ : G × I => Y) (fun p => (ρ p.1).asIso.hom ≫ inc Y (p.1 • p.2))

def forgetG (H : Type) (J : Type) (S : Scheme.{0}) : copies (H × J) S ⟶ copies J S :=
  Sigma.desc (f := fun _ : H × J => S) (fun p => inc S p.2)

def projection : copies I Y ⟶ quotient ρ f hf I :=
  Sigma.desc (f := fun _ : I => Y) (label ρ f hf)

theorem diagonal : action ρ I ≫ projection ρ f hf I =
    forgetG G I Y ≫ projection ρ f hf I := by
  refine Sigma.hom_ext _ _ fun p => ?_
  unfold action projection forgetG inc
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
    Sigma.ι_comp_desc, label_deck]

theorem is_coequalizer :
    Nonempty (IsColimit (Cofork.ofπ (projection ρ f hf I) (diagonal ρ f hf I))) := by
  suffices h : ∀ (s : Cofork (action ρ I) (forgetG G I Y)),
      ∃! t : quotient ρ f hf I ⟶ s.pt, projection ρ f hf I ≫ t = s.π by
    choose t ht hu using h
    exact ⟨Cofork.IsColimit.mk _ t ht hu⟩
  intro s
  let k := fun i : I => inc Y i ≫ s.π
  have hk : ∀ g i, (ρ g).asIso.hom ≫ k (g • i) = k i := by
    intro g i
    have e := congrArg (fun q => inc Y (g, i) ≫ q) s.condition
    unfold inc action forgetG at e
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, Category.assoc] at e
    exact e
  obtain ⟨q, hq, hu⟩ := existsUnique_desc ρ f hf k hk
  refine ⟨q, Sigma.hom_ext _ _ (fun i => ?_), fun t ht => hu t fun i => ?_⟩
  · unfold projection
    rw [Sigma.ι_comp_desc_assoc, hq]
  · have e := congrArg (fun v => inc Y i ≫ v) ht
    unfold projection inc at e
    rw [Sigma.ι_comp_desc_assoc] at e
    exact e

variable {I}

theorem unique_iso_over (T : Scheme.{0}) (p : T ⟶ X) (u : I → (Y ⟶ T))
    (hp : ∀ i, u i ≫ p = f)
    (hu : ∀ g i, (ρ g).asIso.hom ≫ u (g • i) = u i)
    (hT : ∀ (Z : Scheme.{0}) (r : Z ⟶ X) (k : I → (Y ⟶ Z)),
      (∀ i, k i ≫ r = f) → (∀ g i, (ρ g).asIso.hom ≫ k (g • i) = k i) →
      ∃! t : T ⟶ Z, t ≫ r = p ∧ ∀ i, u i ≫ t = k i) :
    ∃! e : quotient ρ f hf I ≅ T,
      e.hom ≫ p = toBase ρ f hf I ∧ ∀ i, label ρ f hf i ≫ e.hom = u i := by
  obtain ⟨a, ⟨hap, ha⟩, huniq⟩ := existsUnique_desc_over ρ f hf p u hp hu
  obtain ⟨b, hbp, hb⟩ := (hT _ (toBase ρ f hf I) (label ρ f hf)
    (label_toBase ρ f hf) (label_deck ρ f hf)).exists
  have hab : a ≫ b = 𝟙 _ := label_ext ρ f hf fun i => by
    rw [← Category.assoc, ha, hb, Category.comp_id]
  have hba : b ≫ a = 𝟙 _ := (hT T p u hp hu).unique
    ⟨by rw [Category.assoc, hap, hbp], fun i => by rw [← Category.assoc, hb, ha]⟩
    ⟨by rw [Category.id_comp], fun i => by rw [Category.comp_id]⟩
  exact ⟨⟨a, b, hab, hba⟩, ⟨hap, ha⟩, fun e he => Iso.ext (huniq e.hom he)⟩

end Liu1912.CurveQuotient.Coequalizer
