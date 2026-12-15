/- Reading edition
Combines smooth tower and chart hypotheses with nonvanishing of pulled back ideals to
obtain local monomial generators and differential expansions.
-/

import P.Hyperbolicity.P.PrimeParametersInRegularLocalRings
import P.Hyperbolicity.M.MonomialFactorizationFromRadicals
import P.Hyperbolicity.S.SmoothChartCotangentDimensions
import P.Hyperbolicity.G.GluingHomogeneousChartIdeals
import P.Hyperbolicity.M.ModelSchemeRealization

noncomputable section

open CategoryTheory AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 MvPolynomial

namespace ArithmeticCore.Hyperbolic2.Log2

namespace LocalMonomialGenerators

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_localRing_iff_exists_preimage (Y : ImportedModel k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.chart2 b))
    (w : K) : w ∈ Y.localRing2 b q ↔ ∃ t, localizationToField (Y.chart2 b) q t = w := by
  constructor
  · rintro ⟨s, hs, hSwap⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, hSwap⟩ : Y.chart2 b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [localizationToField, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (localizationToField (Y.chart2 b) q) hst
    rw [map_mul, localizationToField_algebraMap, localizationToField_algebraMap] at h
    rw [mul_comm, h]
    exact a.2

theorem exists_nonempty_smooth_tower [CharZero k] (hModel23 : SchemeGeometryWitnessExistence) {Y₀ : ImportedModel k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : IsChartCover Y₀ f) :
    ∃ t : SchemeGeometry.BlowupSequence2 X, Nonempty t.top ∧ Smooth (t.finalMap ≫ f) := by
  obtain ⟨R, hR⟩ := hModel23
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ModelScheme.realizesModelCharts_finiteType_reduced hY
  obtain ⟨hOff2, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).finalMap ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, hOff2⟩

theorem smooth_chart_of_smooth {Y : ImportedModel k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X}
    (hι : IsModelChartCover Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.chart2 b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem quasiCompact_of_chart_cover {Y : ImportedModel k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X} (hι : IsModelChartCover Y F η ι) : QuasiCompact F :=
  (ModelScheme.realizesModelCharts_finiteType_reduced ⟨ι, η, hι⟩).2.1

theorem ideal_comap_ne_bot_of_generator {Y₀ : ImportedModel k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {basePoint22 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.chart2 b)) ⟶ X₀}
    (hc₀ : IsModelChartCover Y₀ f₀ basePoint22 ι₀) (hg₀ : IsGenericFieldPoint basePoint22) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.chart2 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalkToField basePoint22 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalkIdeal J₀ x = Ideal.span (Set.range e))
    (hNonzero : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : IsGenericFieldPoint η₁) (hπ : η₁ ≫ π = basePoint22) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (specClosedPoint K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := hNonzero
  have h0 : stalkIdeal (J₀.comap π) x₁ = ⊥ := by rw [hbot, stalkIdeal_bot]
  rw [stalkIdeal_comap, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := stalkToField_stalkMap π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem local_monomial_data_of_stalk [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : IsGenericFieldPoint η) {Y : ImportedModel k K} {n s d : ℕ} (hK : HasTrdeg2 k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.chart2 b)] (q : PrimeSpectrum (Y.chart2 b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, localizationToField (Y.chart2 b) q (e r) = stalkToField η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (hSpanEq31 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : SchemeGeometry.isRegularSystemOfParameters _ m z) (S : Finset (Fin m))
    (hRadical6 : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (hWitness : v ∈ Y.localRing2 b q) (hv' : v⁻¹ ∈ Y.localRing2 b q) (hVNe2 : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = stalkToField η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing2 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing2 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing2 b q →
          w / z i ∈ Y.localRing2 b q) ∧
      (∀ w ∈ Y.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing2 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.localRing2 b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.localRing2 b q := by
  classical
  have hφ : Function.Injective (stalkToField η hη y) := stalkToField_injective2 η hη y
  set φ := stalkToField η hη y with hPhiEq4
  have hO : ∀ w, w ∈ Y.localRing2 b q ↔ ∃ r, φ r = w := by
    intro w
    rw [mem_localRing_iff_exists_preimage]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [smooth_chart_maximalIdeal_spanFinrank Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := regular_parameter_prime hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    distinct_parameters_not_dvd hz hij
  obtain ⟨u, a, hUpperBound10⟩ := eq_unit_mul_prime_powers_of_radical z hp S h0 hRadical6
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := exists_generator_associated ε hh hSpanEq31
  have hZero : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hZero i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have hEpsMul : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, hUpperBound10, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp hWitness
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, hZero i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (hZero i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (hZero i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have hSpan : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := field_differential_eq_local_sum Y b q hq (e ∘ z) hSpan (e r)
    refine ⟨fun i => localizationToField _ q (c i), fun i => (mem_localRing_iff_exists_preimage Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, hEpsMul]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ hVNe2)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, hEpsMul, map_units_inv]
    field_simp [hU (u' * u), hP0, hVNe2]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hVNe2)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := hSpanEq31 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, hUpperBound10, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem local_monomial_data_of_chart_cover [CharZero k] {Y₀ : ImportedModel k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {basePoint22 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.chart2 b)) ⟶ X₀} (hc₀ : IsModelChartCover Y₀ f₀ basePoint22 ι₀)
    (hg₀ : IsGenericFieldPoint basePoint22) {n s d : ℕ} (hK : HasTrdeg2 k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.chart2 c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalkToField basePoint22 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalkIdeal J₀ x = Ideal.span (Set.range e))
    {Y : ImportedModel k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.chart2 b)) ⟶ X}
    (hc : IsModelChartCover Y F η ι) (hg : IsGenericFieldPoint η) (π : X ⟶ X₀) (hπ : η ≫ π = basePoint22)
    (hCartier : SchemeGeometry.isEffectiveCartierIdeal (J₀.comap π)) (hSnc : SchemeGeometry.hasSimpleNormalCrossings (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.chart2 b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.chart2 b₀ ≤ Y.chart2 b) (q : PrimeSpectrum (Y.chart2 b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing2 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing2 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing2 b q →
          w / z i ∈ Y.localRing2 b q) ∧
      (∀ w ∈ Y.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing2 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing2 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing2 b q := by
  have : IsIntegral X := isIntegral_of_model_chart_cover hc
  obtain ⟨e, he⟩ := exists_stalk_equiv_chart_localization hc hg b q _ rfl
  have hAevalMem : ∀ r, stalkToField η hg ((ι b).base q) r ∈ Y.localRing2 b q := fun r =>
    (mem_localRing_iff_exists_preimage Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, hEZero⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨offset2, heAux15⟩ := exists_stalk_equiv_chart_localization hc₀ hg₀ c q₀ _ hq₀
  have hE : stalkIdeal (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [stalkIdeal_comap, hEZero, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, hJAux⟩ := hCartier ((ι b).base q)
  have hSpanEq31 : stalkIdeal (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [stalkIdeal_eq_map_germ _ U hU, hJAux, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have hhNonneg2 : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, hFixedPair, S, hfJ, hUProp⟩ := hSnc ((ι b).base q)
  have hRadical6 : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (hFixedPair i)} := by
    rw [← hSpanEq31, ← stalkIdeal_radical, stalkIdeal_eq_map_germ _ U' hU', hUProp, Ideal.map_span,
      Set.image_singleton, map_prod]
  have hRecover : ∀ w ∈ Y.chart2 b, w ∈ Y.localRing2 b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have hWitness : Y₀.x c / Y₀.x b₀ ∈ Y.localRing2 b q :=
    hRecover _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.localRing2 b q := by
    rw [inv_div]
    set a : Y₀.chart2 c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := heAux15 (offset2.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = stalkToField basePoint22 hg₀ _ (offset2.symm (algebraMap _ _ a)) :=
      (localizationToField_algebraMap _ q₀ a).symm.trans h1
    have h2 := stalkToField_stalkMap π hg₀ hg hπ ((ι b).base q) (offset2.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.localRing2 b q
    rw [h3, ← h2]
    exact hAevalMem _
  have hVNe2 : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨hScaleBound15, a, l, h1, h2, h3, h4, h5⟩ := local_monomial_data_of_stalk hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ hhNonneg2 (hE.symm.trans hSpanEq31) hreg _ hfJ S
    hRadical6 _ hWitness hv' hVNe2 (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [stalkToField_stalkMap π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨hScaleBound15, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end LocalMonomialGenerators

open LocalMonomialGenerators in
theorem smooth_model_monomial_step : ExtensionCompanionStep := by
  intro hModel23 exists_refinement3 exists_model hExpansionInput k K _ _ _ _ Y₀ n s d g hK hg hNonzero
  obtain ⟨X₀, f₀, ι₀, basePoint22, hc₀⟩ := exists_model k K Y₀
  have hThetaNe : IsModelChartCover Y₀ f₀ basePoint22 ι₀ := hc₀
  have hg₀ := generic_of_model_chart_cover hThetaNe
  obtain ⟨J₀, hJ₀⟩ := exists_ideal_with_chart_generators hThetaNe hg₀ g hg
  obtain ⟨t₀, ht₀, hSmallLe⟩ := exists_nonempty_smooth_tower hModel23 ⟨ι₀, basePoint22, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := hExpansionInput k K Y₀ X₀ f₀ basePoint22 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := generic_of_model_chart_cover hc₁
  have := isIntegral_of_model_chart_cover hc₁
  have := hSmallLe
  have : QuasiCompact (t₀.finalMap ≫ f₀) := quasiCompact_of_chart_cover hc₁
  have hJ₁ : J₀.comap t₀.finalMap ≠ ⊥ := ideal_comap_ne_bot_of_generator hThetaNe hg₀ hJ₀ hNonzero t₀.finalMap hg₁ hη₁
  obtain ⟨t₁, ht₁, hFormAux2, hCartier, hSnc⟩ := exists_refinement3 k t₀.top (t₀.finalMap ≫ f₀) (J₀.comap t₀.finalMap) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := hExpansionInput k K Y₁ t₀.top (t₀.finalMap ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := generic_of_model_chart_cover hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at hCartier
  rw [support_pullback_eq_radical_comap, ← Scheme.IdealSheafData.comap_comp] at hSnc
  refine ⟨Y, fun b => ?_⟩
  have hsb : Algebra.Smooth k (Y.chart2 b) := smooth_chart_of_smooth hc₂ hFormAux2 b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨hsb, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact local_monomial_data_of_chart_cover hThetaNe hg₀ hK hJ₀ hc₂ hg₂ (t₁.finalMap ≫ t₀.finalMap)
    (by rw [← Category.assoc, hη₂, hη₁]) hCartier hSnc b b₀ (hb₀.trans hb₁) q hq

end ArithmeticCore.Hyperbolic2.Log2
