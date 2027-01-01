module

public import CurveSpec

/-! Completion of an affine spectrum at a closed point, functorially
for maps of pointed spectra. -/

@[expose] public section
noncomputable section
namespace Liu1912.CurveSpec
open AlgebraicGeometry CategoryTheory CurveScheme AdicCompletion IsLocalRing

section

variable {A B C E : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
  {p : Ideal A} {q : Ideal B} {r : Ideal C} {s : Ideal E}

/-- A commutative square of ring maps induces a square on the entire
completions, by reduction at each finite level. -/
theorem formal_square (f : A →+* B) (g : C →+* E) (u : A →+* C) (v : B →+* E)
    (hf : p ≤ q.comap f) (hg : r ≤ s.comap g) (hu : p ≤ r.comap u) (hv : q ≤ s.comap v)
    (comm : ∀ a, g (u a) = v (f a)) :
    (FormalMap.pull g hg).comp (FormalMap.pull u hu) =
      (FormalMap.pull v hv).comp (FormalMap.pull f hf) := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective _ _ a
  apply ext_evalₐ
  intro n
  rw [RingHom.comp_apply, RingHom.comp_apply, FormalMap.pull_eval, FormalMap.pull_eval,
    FormalMap.pull_eval, FormalMap.pull_eval, evalₐ_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, comm]

end

variable {A B : Type} [CommRing A] [CommRing B]

def germ (p : Ideal A) [p.IsPrime] : A →+* (space A).presheaf.stalk (point p) :=
  (StructureSheaf.toStalk A ⟨p, inferInstance⟩).hom

theorem pointPull_self {X Y : Scheme.{0}} (f : Y ⟶ X) (y : Y) :
    pointPull f (rfl : f y = f y) = (f.stalkMap y).hom := by
  simp only [pointPull, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]

theorem germ_pull (f : A →+* B) {p : Ideal A} [p.IsPrime] {q : Ideal B} [q.IsPrime]
    (h : Spec.map (CommRingCat.ofHom f) (point q) = point p) (a : A) :
    pointPull (Spec.map (CommRingCat.ofHom f)) h (germ p a) = germ q (f a) := by
  have hp : p = q.comap f := (congrArg PrimeSpectrum.asIdeal h).symm
  subst p
  refine (DFunLike.congr_fun (pointPull_self (Spec.map (CommRingCat.ofHom f)) (point q)) _).trans ?_
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (stalkMap_toStalk (CommRingCat.ofHom f) ⟨q, inferInstance⟩)) a

def completed (p : Ideal A) [p.IsMaximal] : AdicCompletion p A ≃+* completedAt (point p) := by
  let _ := (germ p).toAlgebra
  have : IsLocalization.AtPrime ((space A).presheaf.stalk (point p)) p :=
    StructureSheaf.IsLocalization.to_stalk A ⟨p, inferInstance⟩
  exact completionLocalization p ((space A).presheaf.stalk (point p))

theorem completed_apply (p : Ideal A) [p.IsMaximal] (a : A) :
    completed p (algebraMap A _ a) =
      algebraMap ((space A).presheaf.stalk (point p)) _ (germ p a) := by
  let _ := (germ p).toAlgebra
  have : IsLocalization.AtPrime ((space A).presheaf.stalk (point p)) p :=
    StructureSheaf.IsLocalization.to_stalk A ⟨p, inferInstance⟩
  exact FormalMap.pull_affine _ (localization_le p ((space A).presheaf.stalk (point p))) a

theorem germ_le (p : Ideal A) [p.IsMaximal] :
    p ≤ (maximalIdeal ((space A).presheaf.stalk (point p))).comap (germ p) := by
  let _ := (germ p).toAlgebra
  have : IsLocalization.AtPrime ((space A).presheaf.stalk (point p)) p :=
    StructureSheaf.IsLocalization.to_stalk A ⟨p, inferInstance⟩
  exact localization_le p ((space A).presheaf.stalk (point p))

theorem completed_square (f : A →+* B) {p : Ideal A} [p.IsMaximal] {q : Ideal B} [q.IsMaximal]
    (h : Spec.map (CommRingCat.ofHom f) (point q) = point p) (le : p ≤ q.comap f) :
    (completedPull (Spec.map (CommRingCat.ofHom f)) h).comp (completed p).toRingHom =
      (completed q).toRingHom.comp (FormalMap.pull f le) := by
  have := local_pointPull _ h
  exact formal_square f (pointPull _ h) (germ p) (germ q) le
    (Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (pointPull _ h)))
    (germ_le p) (germ_le q) (germ_pull f h)

end Liu1912.CurveSpec
