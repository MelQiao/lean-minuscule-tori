module

public import CurveAuxiliary

/-! Pull the W-quotient values from the connected auxiliary curve to
the regular cover. This works even before connectedness of the latter.
We use it to prove descent of the smaller set of full-group invariants. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan
open AlgebraicGeometry CategoryTheory CurveScheme TopologicalSpace

variable {X V Z : Scheme.{0}} {G Δ : Type} [Group G] [Group Δ]
    {q : V ⟶ X} {τ : G →* Aut V} {δ : G →* Δ} {d₀ : Z ⟶ X} {σ : Δ →* Aut Z}
    (E : Auxiliary q τ δ d₀ σ) (S : X.Opens)

theorem Auxiliary.domain : q ⁻¹ᵁ S = E.map ⁻¹ᵁ (d₀ ⁻¹ᵁ S) := by
  rw [← Scheme.Hom.comp_preimage, E.base]

def Auxiliary.pull : Γ(Z, d₀ ⁻¹ᵁ S) →+* Γ(V, q ⁻¹ᵁ S) :=
  (E.map.appLE _ _ (E.domain S).le).hom

theorem Auxiliary.pull_over (b : Γ(X, S)) :
    E.pull S (d₀.app S b) = q.app S b := by
  have he : (E.map ≫ d₀).appLE S (q ⁻¹ᵁ S) (E.domain S).le = q.app S := by
    exact (show ∀ (j : V ⟶ X), j = q → ∀ h, j.appLE S (q ⁻¹ᵁ S) h = q.app S from by
      rintro j rfl h; exact Scheme.Hom.appLE_eq_app _) _ E.base _
  exact congrArg (fun a : Γ(X, S) ⟶ Γ(V, q ⁻¹ᵁ S) => a b)
    ((Scheme.Hom.comp_appLE E.map d₀ S (q ⁻¹ᵁ S) (E.domain S).le).symm.trans he)

variable (base : ∀ g, (τ g).asIso.hom ≫ q = q)

theorem Auxiliary.pull_move (g : G) (b : Γ(Z, d₀ ⁻¹ᵁ S)) :
    E.pull S (deckMap σ (stable_preimage σ d₀ E.deck S) (δ g) b) =
      deckMap τ (stable_preimage τ q base S) g (E.pull S b) := by
  suffices he : (E.pull S).comp (deckMap σ (stable_preimage σ d₀ E.deck S) (δ g)) =
      (deckMap τ (stable_preimage τ q base S) g).comp (E.pull S) from DFunLike.congr_fun he b
  unfold Auxiliary.pull deckMap
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (show ∀ (j k : V ⟶ Z), j = k → ∀ h m,
    (j.appLE (d₀ ⁻¹ᵁ S) (q ⁻¹ᵁ S) h).hom = (k.appLE (d₀ ⁻¹ᵁ S) (q ⁻¹ᵁ S) m).hom from
    by rintro j _ rfl _ _; rfl) _ _ (E.move g).symm _ _

theorem Auxiliary.pull_injective [Etale q] [Etale d₀] [Nonempty V]
    [NoetherianSpace V] [AlgebraicGeometry.IsIntegral Z] :
    Function.Injective (E.pull S) := by
  have : Etale (E.map ≫ d₀) := by rw [E.base]; infer_instance
  have := Etale.of_comp E.map d₀
  have : IsDominant E.map := ⟨E.map.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant E.map
  have aux (W : V.Opens) (e : W = E.map ⁻¹ᵁ (d₀ ⁻¹ᵁ S)) :
      Function.Injective (E.map.appLE (d₀ ⁻¹ᵁ S) W e.le) := by
    subst W
    rw [Scheme.Hom.appLE_eq_app]
    exact E.map.app_injective _
  exact aux _ (E.domain S)

end Liu1912.Cartan
