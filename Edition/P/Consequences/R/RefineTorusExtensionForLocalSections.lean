/- Reading edition
Uses affine chart coordinate rings and local lifting covers to construct a naturally
equivalent torus extension with functorial sections on every refined chart.
-/

module
public import P.Consequences.T.TorusExtensionProjectiveModelConditions
public import P.Consequences.R.RefinedProjectiveGroupCharts
public import P.Consequences.H.HomogeneousRefinementOfChartCovers

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace DeriveTorusExtensionModel

def chartIdeal {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    Ideal (MvPolynomial (Fin (n + 1)) k) :=
  Ideal.span (insert (MvPolynomial.X b - 1) (Set.range σ))

def chartEval4 {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type} [CommRing R]
    [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0) :
    MvPolynomial (Fin (n + 1)) k ⧸ chartIdeal σ b →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun a ha => by
    have hle : chartIdeal σ b ≤ RingHom.ker (aeval x : MvPolynomial (Fin (n + 1)) k →ₐ[k] R) := by
      rw [chartIdeal, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact RingHom.mem_ker.2 (by simp [hxb])
      · exact RingHom.mem_ker.2 (hx j)
    exact RingHom.mem_ker.1 (hle ha)

theorem chart_eval_mk {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) {R : Type}
    [CommRing R] [Algebra k R] (x : Fin (n + 1) → R) (hxb : x b = 1) (hx : ∀ j, aeval x (σ j) = 0)
    (p : MvPolynomial (Fin (n + 1)) k) : chartEval4 σ b x hxb hx (Ideal.Quotient.mk _ p) = aeval x p :=
  rfl

theorem quotient_coord_eq_one_and_equations {n : ℕ} {κ : Type} (σ : κ → MvPolynomial (Fin (n + 1)) k) (b : Fin (n + 1)) :
    (Ideal.Quotient.mk (chartIdeal σ b) (MvPolynomial.X b) = 1) ∧
      ∀ j, aeval (fun l => Ideal.Quotient.mk (chartIdeal σ b) (MvPolynomial.X l)) (σ j) = 0 := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← map_one (Ideal.Quotient.mk (chartIdeal σ b)), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · rw [← HomogeneousChartCover.quotient_mk_aeval2, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

theorem exists_embedInterval_eq {T : ProjectiveGroupFunctor ρ} (hT : ∀ j, T.degreeBound30 j) {t : ℕ} (E : TorusExtension T t)
    (b : Fin (r + 1)) : ∃ (m : ℕ) (g a : Fin m → MvPolynomial (Fin (r + 1)) k),
      (∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
        ∑ i, aeval x (a i) * aeval x (g i) = 1) ∧
      ∀ i (R : Type) [CommRing R] [Algebra k R] (P : T.CoordinateFamily R) (x : Fin (r + 1) → R), T.FieldInequalityAt P b x →
        IsUnit (aeval x (g i)) → ∃ Q : E.CoordinateFamily R, E.proj Q = P := by
  classical
  obtain ⟨xZero, hx₀⟩ := quotient_coord_eq_one_and_equations ρ b
  obtain ⟨P₀, hP₀⟩ := T.exists_point_of_chart_solution (hT b) xZero hx₀
  obtain ⟨s, hs, hQ⟩ := E.lift P₀
  obtain ⟨t', htSpec, htLower⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 hs)
  obtain ⟨c, hc⟩ := Submodule.mem_span_finset'.1 htLower
  let e := t'.equivFin
  refine ⟨t'.card, fun i => (Ideal.Quotient.mk_surjective (e.symm i).1).choose,
    fun i => (Ideal.Quotient.mk_surjective (c (e.symm i))).choose, ?_, ?_⟩
  · intro R _ _ x hxb hx
    have key : ∀ p, aeval x p = chartEval4 ρ b x hxb hx (Ideal.Quotient.mk _ p) := fun p => rfl
    simp only [key, (Ideal.Quotient.mk_surjective _).choose_spec]
    rw [← map_one (chartEval4 ρ b x hxb hx), ← hc, map_sum]
    simp only [smul_eq_mul, map_mul]
    exact Fintype.sum_equiv e.symm _ _ fun i => rfl
  · intro i R _ _ P x hx hu
    obtain ⟨hxb, hRhoEvalZero⟩ := T.pointLift hx
    obtain ⟨Q, hQ'⟩ := hQ _ (htSpec (e.symm i).2)
    have hRealization : IsUnit (chartEval4 ρ b x hxb hRhoEvalZero (e.symm i).1) := by
      rw [← (Ideal.Quotient.mk_surjective (e.symm i).1).choose_spec, chart_eval_mk]
      exact hu
    let φ := IsLocalization.Away.liftAlgHom (S := Localization.Away (e.symm i).1) _ hRealization
    have hφ : φ.comp (IsScalarTower.toAlgHom k _ (Localization.Away (e.symm i).1)) =
        chartEval4 ρ b x hxb hRhoEvalZero := by
      ext a
      simp [φ, IsLocalization.Away.liftAlgHom_apply]
    refine ⟨E.map φ Q, ?_⟩
    rw [E.proj_map, hQ', T.map_map, hφ]
    have h := T.mapsTo3 (chartEval4 ρ b x hxb hRhoEvalZero) hP₀
    have hxx : (fun l => chartEval4 ρ b x hxb hRhoEvalZero (Ideal.Quotient.mk _ (MvPolynomial.X l))) = x :=
      funext fun l => by rw [chart_eval_mk, aeval_X]
    rw [hxx] at h
    exact T.ext h hx

def transportTorusExtension (F : HomogeneousChartCover ρ) (hρ : Homogeneous2 ρ) {T : ProjectiveGroupFunctor ρ} (hT : ∀ j, T.degreeBound30 j) {t : ℕ}
    (E : TorusExtension T t) : TorusExtension (F.group hρ T hT) t where
  CoordinateFamily := E.CoordinateFamily
  group := E.group
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  proj := E.proj
  proj_map := E.proj_map
  torusElement := E.torusElement
  torusElementMap := E.torusElementMap
  torusElementInjective h := E.torusElementInjective h
  exact := E.exact
  lift := E.lift

theorem sections_of_refined_chart_lifts (F : HomogeneousChartCover ρ) (hρ : Homogeneous2 ρ) {T : ProjectiveGroupFunctor ρ} (hT : ∀ j, T.degreeBound30 j)
    {t : ℕ} (E : TorusExtension T t)
    (hE : ∀ d (R : Type) [CommRing R] [Algebra k R] (P : T.CoordinateFamily R) (x : Fin (r + 1) → R), T.FieldInequalityAt P (F.chart2 d) x →
      IsUnit (aeval x (F.Φ d)) → ∃ Q : E.CoordinateFamily R, E.proj Q = P) :
    (transportTorusExtension F hρ hT E).HasNaturalChartSections := by
  intro d
  obtain ⟨hZAux2, hz⟩ := quotient_coord_eq_one_and_equations F.indexedChartEquation d
  obtain ⟨P₀, hP₀⟩ := (F.group hρ T hT).exists_point_of_chart_solution trivial hZAux2 hz
  obtain ⟨-, x, u, hx, hzu⟩ := id hP₀
  have hu : IsUnit (aeval x (F.Φ d)) := IsUnit.of_mul_eq_one_right u (by rw [← hzu d]; exact hZAux2)
  obtain ⟨Q₀, hQ3⟩ := hE d _ P₀ x hx hu
  refine ⟨fun R _ _ z => E.map (chartEval4 F.indexedChartEquation d z.1 z.2.1 z.2.2) Q₀, ?_, ?_⟩
  · intro R _ _ z
    change (F.group hρ T hT).FieldInequalityAt (E.proj (E.map _ Q₀)) d z.1
    rw [E.proj_map, hQ3]
    have h := (F.group hρ T hT).mapsTo3 (chartEval4 F.indexedChartEquation d z.1 z.2.1 z.2.2) hP₀
    have hzAux : (fun l => chartEval4 F.indexedChartEquation d z.1 z.2.1 z.2.2 (Ideal.Quotient.mk _ (MvPolynomial.X l))) = z.1 :=
      funext fun l => by rw [chart_eval_mk, aeval_X]
    rw [hzAux] at h
    exact h
  · intro R S _ _ _ _ f z y hzy
    change E.map f (E.map _ Q₀) = E.map _ Q₀
    rw [E.map_map]
    have hcomp : f.comp (chartEval4 F.indexedChartEquation d z.1 z.2.1 z.2.2) = chartEval4 F.indexedChartEquation d y.1 y.2.1 y.2.2 := by
      apply Ideal.Quotient.algHom_ext k
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, chart_eval_mk, aeval_X, hzy l]
    rw [hcomp]

theorem nonempty_of_chart_unit_identities {T : ProjectiveGroupFunctor ρ} {m : Fin (r + 1) → ℕ} (a g : ∀ b, Fin (m b) → MvPolynomial (Fin (r + 1)) k)
    (hga : ∀ b (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → (∀ j, aeval x (ρ j) = 0) →
      ∑ i, aeval x (a b i) * aeval x (g b i) = 1) : Nonempty (Σ b, Fin (m b)) := by
  obtain ⟨j, x, hx⟩ := T.cover (0 : T.CoordinateFamily k)
  obtain ⟨hxj, hRhoEvalZero⟩ := T.pointLift hx
  have h := hga j k x hxj hRhoEvalZero
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · haveI : IsEmpty (Fin (m j)) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact absurd h zero_ne_one
  · exact ⟨⟨j, ⟨0, h0⟩⟩⟩

end DeriveTorusExtensionModel

theorem TorusExtension.exists_equiv_extension_with_sections (hρ : Homogeneous2 ρ) {T : ProjectiveGroupFunctor ρ} (hT : ∀ j, T.degreeBound30 j) {t : ℕ}
    (X : TorusExtension T t) :
    ∃ (r₁ n₁ : ℕ) (ρ₁ : Fin n₁ → MvPolynomial (Fin (r₁ + 1)) k) (T₁ : ProjectiveGroupFunctor ρ₁) (X₁ : TorusExtension T₁ t)
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.CoordinateFamily R ≃+ X₁.CoordinateFamily R), Homogeneous2 ρ₁ ∧ (∀ j, T₁.degreeBound30 j) ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.CoordinateFamily R),
        φ S (X.map f P) = X₁.map f (φ R P)) ∧ X₁.HasNaturalChartSections := by
  choose m g a hga hlift using DeriveTorusExtensionModel.exists_embedInterval_eq hT X
  obtain ⟨F, hF⟩ := exists_refinement_of_chart_covers hρ g a hga (DeriveTorusExtensionModel.nonempty_of_chart_unit_identities (T := T) a g hga)
  refine ⟨F.r₁, F.relationCount, F.indexedChartEquation, F.group hρ T hT, DeriveTorusExtensionModel.transportTorusExtension F hρ hT X,
    fun R _ _ => AddEquiv.refl _, F.relations_homogeneous hρ, fun _ => trivial, fun _ _ _ _ _ _ _ _ => rfl, ?_⟩
  refine DeriveTorusExtensionModel.sections_of_refined_chart_lifts F hρ hT X fun d R _ _ P x hx hu => ?_
  obtain ⟨i, hi⟩ := hF d
  obtain ⟨h, hh⟩ := hi R x (T.pointLift hx).1
  exact hlift _ i R P x hx (isUnit_of_mul_isUnit_left (hh ▸ hu))

end ArithmeticResults.LogCotangent2
