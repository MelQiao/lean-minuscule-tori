module

public import CurveEtaleFactor
public import CurveQuotientChart

/-! Liu v3 pp. 383–384. Keep the original diagram point z fixed.
An arbitrary cameral point need not project to z. Its projection
selects exactly one translate of the originally chosen disc. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveScheme
open AlgebraicGeometry CategoryTheory CurveSpec Quadratic

variable {X Y Z : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)} {p : Z ⟶ X}
    {x : X} {z : Z} {hz : p z = x} {d : completedAt x ≃+* O} {dz : completedAt z ≃+* O}
    (A : EtaleChoice π p hz d dz)

include A in
theorem EtaleChoice.translate {w : Z} (hw : p w = x)
    (u : Z ≅ Z) (hu : u.hom ≫ p = p) (e : u.hom z = w) :
    let dw := (openPull u.hom e).trans dz
    EtaleChoice π p hw d dw ∧ formalDisc dw = formalDisc dz ≫ u.hom ∧
      puncturedDisc dw = puncturedDisc dz ≫ u.hom ∧ basePoint dw = basePoint dz ≫ u.hom := by
  let dw := (openPull u.hom e).trans dz
  have hf : formalDisc dw = formalDisc dz ≫ u.hom := by
    have h := formalDisc_map u.hom e dw dz (RingHom.id O) (fun _ => rfl)
    exact (h.trans ((congrArg (· ≫ formalDisc dw) (Spec.map_id (.of O))).trans
      (Category.id_comp _))).symm
  have hp : puncturedDisc dw = puncturedDisc dz ≫ u.hom := by
    rw [puncturedDisc, hf, puncturedDisc, Category.assoc]
  refine ⟨⟨A.base, ?_, ?_⟩, hf, hp, ?_⟩
  · subst w
    intro c
    change dz (completedPull u.hom rfl _) = _
    rw [completedPull_rfl, germConstant_pull, ← Category.assoc, hu]
    exact A.above c
  · intro b
    change dz (completedPull u.hom e (completedPull p hw b)) = _
    rw [← RingHom.comp_apply, pull_comp p u.hom p hu hw e hz, A.pull]
  · change basePoint dw = _
    rw [basePoint, hp, basePoint, Category.assoc]

variable {Δ : Type} [Group Δ] (σ : Δ →* Aut Z) (deck : ∀ g, (σ g).asIso.hom ≫ p = p)
    (tor : ∀ v : Z, IsClosed {p v} → ∀ w : Z, p w = p v → ∃! g : Δ, (σ g).asIso.hom v = w)
    {f : Y ⟶ X} {aux : Y ⟶ Z} {y : Y} {dc : completedAt y ≃+* O}

include A deck tor in
theorem EtaleChoice.factor_all (hx : IsClosed {x}) (base : aux ≫ p = f) (hy : f y = x)
    {r : O →+* O} (pull : ∀ b, dc (completedPull f hy b) = r (d b)) :
    ∃! g : Δ, ∃ e : (σ g).asIso.hom z = aux y,
      (g = 1 ↔ aux y = z) ∧
      (∀ b, dc (completedPull aux rfl b) = r (dz (completedPull (σ g).asIso.hom e b))) ∧
      formalDisc dc ≫ aux =
        Spec.map (CommRingCat.ofHom r) ≫ formalDisc dz ≫ (σ g).asIso.hom ∧
      ∀ τ : L →+* L, (∀ b : O, (r b : L) = τ (b : L)) →
        puncturedDisc dc ≫ aux =
          Spec.map (CommRingCat.ofHom τ) ≫ puncturedDisc dz ≫ (σ g).asIso.hom := by
  have hw : p (aux y) = x := by rw [← Scheme.Hom.comp_apply, base, hy]
  obtain ⟨g, e, uniq⟩ := tor z (hz.symm ▸ hx) (aux y) (hw.trans hz.symm)
  obtain ⟨B, hf, hp, _⟩ := A.translate hw (σ g).asIso (deck g) e
  have H := B.factor base hy rfl pull
  refine ⟨g, ⟨e, ⟨?_, ?_⟩, H, ?_, ?_⟩, fun k hk => uniq k hk.choose⟩
  · rintro rfl
    rw [← e, map_one]
    rfl
  · intro he
    exact (uniq 1 (by change (σ 1).asIso.hom z = aux y; rw [he, map_one]; rfl)).symm
  · rw [formalDisc_map aux rfl _ dc r H, hf]
  · intro τ hτ
    rw [puncturedDisc_map aux rfl _ dc r H τ hτ, hp]

end Liu1912.CurveScheme
