module

public import CurveMinPinned

/-! A counterexample to identifying an arbitrary label action from the
two generator hypotheses alone. For full D₄ triality twist by the sign
of the diagram automorphism. This leaves every Weyl action and every
triality cycle unchanged but changes the transpositions. -/

@[expose] public section
noncomputable section
namespace Liu1912.Cartan.Based.Xmin.Triality
open Function

def negLabel : Fin 24 → Fin 24 :=
  #v[20,22,17,23,19,13,21,16,9,8,18,12,11,5,15,14,7,2,10,4,0,6,1,3].get

theorem negLabel_value :
    ∀ t i, D4.table.label (negLabel t) i = -D4.table.label t i := by decide +kernel

theorem fixed :
    (Finset.univ.filter fun i => D4.swap i = i).card = 6 ∧
    (Finset.univ.filter fun i => negLabel (D4.swap i) = i).card = 2 := by decide +kernel

def odd (p : Fin 4 → Fin 4) : Bool := decide (¬ ∀ i, p (p (p i)) = i)

theorem odd_mul :
    ∀ p : Fin 4 → Fin 4, (∀ i j, D4.table.entry (p i) (p j) = D4.table.entry i j) →
    ∀ q : Fin 4 → Fin 4, (∀ i j, D4.table.entry (q i) (q j) = D4.table.entry i j) →
    odd (p ∘ q) = (odd p ^^ odd q) := by decide +kernel

variable {R M N : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {P : RootPairing R ℂ M N}
    {Δ : Type} [Group Δ] {η : Δ →* P.Aut} {B : P.Base}
    {ι : Fin 4 ≃ B.support}
    [P.IsCrystallographic] (c : Numbered B ι D4.table) (H : Pinned η B)

def sign (g : GroupOf η) : Bool := odd (H.nodes ι (diagram η g))

omit [P.IsCrystallographic] in
theorem sign_one : sign (ι := ι) H 1 = false := by
  rw [sign, map_one, show H.nodes ι 1 = id from funext (H.one ι)]
  decide +kernel

include c in
theorem sign_mul (g h : GroupOf η) :
    sign (ι := ι) H (g * h) = (sign (ι := ι) H g ^^ sign (ι := ι) H h) := by
  rw [sign, map_mul, show H.nodes ι (diagram η g * diagram η h) =
    H.nodes ι (diagram η g) ∘ H.nodes ι (diagram η h) from funext (H.mul ι _ _)]
  exact odd_mul _ (H.cartan c _) _ (H.cartan c _)

variable [P.IsRootSystem] [P.IsReduced] [Fintype R]

include c in
theorem commutes (g : GroupOf η) (t : Fin 24) :
    letI := labelAction η c Table.checked_D4
    g • negLabel t = negLabel (g • t) := by
  let _ := labelAction η c Table.checked_D4
  have hn (i : Fin 24) :
      (labels c Table.checked_D4 (negLabel i)).val = -(labels c Table.checked_D4 i).val := by
    apply simple_ext B ι
    intro j
    rw [evaluation, map_neg, evaluation, negLabel_value, Int.cast_neg]
  apply (labels c Table.checked_D4).injective
  apply Subtype.ext
  rw [equivariant, hn, equivariant]
  change (symmetries η g).coweightEquiv.symm (labels c Table.checked_D4 (negLabel t)).val =
    -(symmetries η g).coweightEquiv.symm (labels c Table.checked_D4 t).val
  rw [hn, map_neg]

@[instance_reducible] def alternate : MulAction (GroupOf η) (Fin 24) :=
  letI := labelAction η c Table.checked_D4
  { smul := fun g t => if sign (ι := ι) H g then negLabel (g • t) else g • t
    one_smul := by
      intro t
      change (if sign (ι := ι) H 1 then negLabel ((1 : GroupOf η) • t) else
        (1 : GroupOf η) • t) = t
      rw [sign_one, one_smul]
      rfl
    mul_smul := by
      intro g h t
      have hi : ∀ j, negLabel (negLabel j) = j := by decide +kernel
      change (if sign (ι := ι) H (g * h) then negLabel ((g * h) • t) else (g * h) • t) =
        if sign (ι := ι) H g then negLabel (g •
          (if sign (ι := ι) H h then negLabel (h • t) else h • t))
          else g • (if sign (ι := ι) H h then negLabel (h • t) else h • t)
      rw [sign_mul c H, mul_smul]
      cases hg : sign (ι := ι) H g <;> cases hh : sign (ι := ι) H h <;>
        simp [commutes c, hi] }

theorem witness (hd : 6 ∣ Nat.card Δ) :
    ∃ s : GroupOf η,
      (letI := labelAction η c Table.checked_D4
       ∀ t, s • t = D4.swap t) ∧
      (letI := alternate c H
       (∀ j t, walls (embed η) B ι j • t = D4.table.s j t) ∧
       (∃ g : GroupOf η, ∀ j, g • j = D4.table.d j) ∧
       (∀ t, s • t = negLabel (D4.swap t))) := by
  obtain ⟨δ, hs⟩ := H.swap_D4 c hd
  obtain ⟨γ, hg⟩ := H.diagram_D4 c (dvd_trans (by decide : 3 ∣ 6) hd)
  let _ := labelAction η c Table.checked_D4
  let s : GroupOf η := SemidirectProduct.inr δ
  let g : GroupOf η := SemidirectProduct.inr γ
  have ht : H.nodes ι δ = #v[0,1,3,2].get := by
    funext i
    exact ι.injective (Subtype.ext ((H.index ι δ i).trans (hs i)))
  have hc : H.nodes ι γ = D4.table.perm := by
    funext i
    exact ι.injective (Subtype.ext ((H.index ι γ i).trans (hg i)))
  have hso : sign (ι := ι) H s = true := by
    change odd (H.nodes ι δ) = true
    rw [ht]
    decide +kernel
  have hge : sign (ι := ι) H g = false := by
    change odd (H.nodes ι γ) = false
    rw [hc]
    decide +kernel
  have act_s : ∀ t, s • t = D4.swap t := Xmin.swap η c δ hs
  have act_g : ∀ t, g • t = D4.table.d t :=
    diagram_step η c Table.checked_D4 _ _ D4.table.onto Table.checked_D4.outer γ hg
  refine ⟨s, act_s, ?_, ⟨g, ?_⟩, ?_⟩
  · intro j t
    let w := walls (embed η) B ι j
    have hw : sign (ι := ι) H w = false := by
      change odd (H.nodes ι 1) = false
      rw [show H.nodes ι 1 = id from funext (H.one ι)]
      decide +kernel
    change (if sign (ι := ι) H w then negLabel (w • t) else w • t) = _
    rw [hw]
    exact acts η c Table.checked_D4 j t
  · intro t
    change (if sign (ι := ι) H g then negLabel (g • t) else g • t) = _
    rw [hge]
    exact act_g t
  · intro t
    change (if sign (ι := ι) H s then negLabel (s • t) else s • t) = _
    rw [hso, act_s]
    rfl

end Liu1912.Cartan.Based.Xmin.Triality
