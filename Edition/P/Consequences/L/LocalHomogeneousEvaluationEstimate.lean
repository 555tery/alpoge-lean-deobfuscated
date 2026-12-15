/- Reading edition
Bounds a local logarithmic expression involving a normalized homogeneous polynomial
evaluation using a supremum of absolute values and an explicit correction for coefficients
and archimedean places.
-/

module
public import P.Consequences.C.CotangentMinorNormsAndFrameBounds
public import P.Consequences.B.BoundedDenominatorClearingForMinors
public import P.Consequences.C.CotangentFormsInAffineCoordinates
public import P.Consequences.E.EffectiveIntegralityOfChartMinors
public import P.Consequences.N.NonzeroMinorOfSpanningRows
import P.Vojta.S.SpecializationAndDeterminantBounds
import P.Consequences.B.BoundedCotangentDataProperties
import P.Vojta.A.ArithmeticAndEvaluationBoundProjections

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta AlgebraicSize

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem local_homogeneous_eval_log_bound {G : ℕ → ℕ} (hG : Good G) (hGrowthAux3 : Size2.BoxEstimates G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : CotangentGenerators ρ)
    (hData4 : DataOfSize2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (specialise2 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (hEvalNe50 : aeval z (specialise2 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (uniformThetaSelfBound : ChartLift G θ ρ μ qs e z o B m₀)
    (hRoot5 : Field.LabelHeightStatement G) :
    ∃ (N : ℕ) (𝒢 : Finset uniformThetaSelfBound.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] uniformThetaSelfBound.m ∧
      R ≤ G^[11] uniformThetaSelfBound.m ∧ S.card ≤ G^[11] uniformThetaSelfBound.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ Bounded2 (G^[11] uniformThetaSelfBound.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.IsAdmissible8 (G^[11] uniformThetaSelfBound.m) (fun t : uniformThetaSelfBound.T => uniformThetaSelfBound.w t) 𝒢 ∧
      ∀ φ : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F, uniformThetaSelfBound.Z.IsSpecialization 𝒢 z φ →
      (∀ i, uniformThetaSelfBound.w i ∈ φ.A ∧ φ.val (uniformThetaSelfBound.w i) = chartPoint θ qs e z o i) →
        (fun I => φ.val (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (uniformThetaSelfBound.Z.selectedRowDet (cotangentRows uniformThetaSelfBound.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (specialise2 θ qs))) ≤
            N * Real.log (chartMinorSup uniformThetaSelfBound.Z ω (aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < uniformThetaSelfBound.m := (hG.lowerTail g).trans_le (hm₀.trans uniformThetaSelfBound.params_bounds)
  have hr : r + 1 ≤ uniformThetaSelfBound.m := hData4.r_succ_le_size.trans hgm.le
  have hGenusLe : ω.g ≤ uniformThetaSelfBound.m := hData4.form_count_le.trans hgm.le
  have hθ := hData4.adjoin_theta_eq_top
  have hc := hData4.exists_bounded_specialisation_eq_coeff
  have hg : g ≤ G uniformThetaSelfBound.m := hgm.le.trans (hG.lowerTail _).le
  set t := aeval uniformThetaSelfBound.Z.ξ (specialise2 θ qs) with ht
  set W := cotangentRows uniformThetaSelfBound.Z ω with hW
  set N := G^[6] uniformThetaSelfBound.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, uniformThetaSelfBound.Z.selectedRowDet W I ≠ 0 :=
    exists_det_ne_zero_of_span_eq_top W (cotangent_generator_properties k r ι ρ deg hρ ω uniformThetaSelfBound.Z uniformThetaSelfBound.eqns).2.1
  have hDet3 : ∀ (b : Fin (r + 1)) I, uniformThetaSelfBound.Z.selectedRowDet W I ∈ uniformThetaSelfBound.Z.chartMinors W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → uniformThetaSelfBound.Z.K → (Fin uniformThetaSelfBound.Z.n → Fin ω.g) → uniformThetaSelfBound.Z.K := fun b f₀ I =>
    (uniformThetaSelfBound.Z.selectedRowDet W I / f₀) ^ N / uniformThetaSelfBound.w (ChartVariable.sectionRatio b)
  have hquot : ∀ (b : B) (f₀ : uniformThetaSelfBound.Z.chartMinors W t e b) (I : Fin uniformThetaSelfBound.Z.n → Fin ω.g),
      ∃ S : Finset uniformThetaSelfBound.Z.K, f₀.1 ≠ 0 →
      Field.IsAdmissible8 (G^[8] uniformThetaSelfBound.m) uniformThetaSelfBound.independentCoordinates.y S ∧ (∀ a ∈ S, a ∈ gen uniformThetaSelfBound.parameterFamily3) ∧
      ∀ (F' : Type) [Field F'] (p : ArithmeticCore.V.RationalPoint2 uniformThetaSelfBound.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, uniformThetaSelfBound.chartGeneratorFamily ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (uniformThetaSelfBound.chartGeneratorFamily ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] uniformThetaSelfBound.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have hPowFiveSeven2 : G^[5] uniformThetaSelfBound.m ≤ G^[7] uniformThetaSelfBound.m := hG.iterate_growth_le_tower (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := hRoot5 uniformThetaSelfBound.independentCoordinates (G^[7] uniformThetaSelfBound.m) Unit _ uniformThetaSelfBound.parameterFamily3 (uniformThetaSelfBound.chartGeneratorFamily ω b f₀.1)
        (quot b f₀.1 I) (graded_family_mono hPowFiveSeven2 (uniformThetaSelfBound.graded_parameterFamily hG hr))
        (graded_family_mono hPowFiveSeven2 (uniformThetaSelfBound.graded_chartGeneratorFamily_and_card hG hGrowthAux3 hr hg hGenusLe hc hs hEvalNe50 hB b f₀.2 h0).1)
        (uniformThetaSelfBound.alg_size_minor_ratio_pow_div_section hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b f₀.2 h0 I)
        (uniformThetaSelfBound.isIntegral_chart_minor_power_div hG hGrowthAux3 hr hθ hρ hg hGenusLe hc hs hEvalNe50 hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose paramBound hQuotSpec using hquot
  have hWeightPreserved : ∀ a : uniformThetaSelfBound.Z.K, ∃ c : k, a ∈ gen uniformThetaSelfBound.parameterFamily3 → algebraMap k uniformThetaSelfBound.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen uniformThetaSelfBound.parameterFamily3
      · obtain ⟨c, hc⟩ := uniformThetaSelfBound.exists_algebra_map_eq_of_mem_gen ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull hWeightPreserved using hWeightPreserved
  let nonzero : ∀ b : B, Finset (uniformThetaSelfBound.Z.chartMinors W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (paramBound b f₀ I).image pull
  let 𝒢 : Finset uniformThetaSelfBound.Z.K := insert (uniformThetaSelfBound.Z.selectedRowDet W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    uniformThetaSelfBound.Z.chartMinors W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (uniformThetaSelfBound.Z.chartMinors W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have hInvDetMem : (uniformThetaSelfBound.Z.selectedRowDet W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have hFamilyMem3 : ∀ (b : B) {f}, f ∈ uniformThetaSelfBound.Z.chartMinors W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have hNonzeroFamilyMem : ∀ (b : B) (f₀ : uniformThetaSelfBound.Z.chartMinors W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ uniformThetaSelfBound.Z.chartMinors W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have hQuotMem2 : ∀ (b : B) (f₀ : uniformThetaSelfBound.Z.chartMinors W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin uniformThetaSelfBound.Z.n → Fin ω.g) ≤ G uniformThetaSelfBound.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.twice_pow_le (i := 0) hGenusLe ((Nat.le_succ_of_le uniformThetaSelfBound.derivation_rank_le).trans hr)
  have hNonzeroCard : ∀ b : B, (nonzero b).card ≤ G^[3] uniformThetaSelfBound.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact uniformThetaSelfBound.card_chartMinors_le hG hr hGenusLe t b)
  have hBLe : (Finset.univ : Finset B).card ≤ uniformThetaSelfBound.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] uniformThetaSelfBound.m, lt_of_lt_of_le (by omega) (hG.le_growth_iterate 6 _),
    hG.iterate_growth_le_tower (by norm_num) le_rfl, hG.iterate_growth_le_tower (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have hParamCard : ∀ b f₀ I, f₀ ∈ nonzero b → (paramBound b f₀ I).card ≤ G^[8] uniformThetaSelfBound.m :=
      fun b f₀ I h => (hQuotSpec b f₀ I (Finset.mem_filter.mp h).2).1.1
    have hGrowth : G uniformThetaSelfBound.m * G^[8] uniformThetaSelfBound.m ≤ G^[9] uniformThetaSelfBound.m :=
      hG.val_prod_le_add (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) le_rfl
    have hAux2 : G^[3] uniformThetaSelfBound.m * (G uniformThetaSelfBound.m * G^[8] uniformThetaSelfBound.m) ≤ G^[10] uniformThetaSelfBound.m :=
      hG.val_prod_le_add (hG.iterate_growth_le_tower (by norm_num) le_rfl) hGrowth
    have hEleven : uniformThetaSelfBound.m * (G^[3] uniformThetaSelfBound.m * (G uniformThetaSelfBound.m * G^[8] uniformThetaSelfBound.m)) ≤ G^[11] uniformThetaSelfBound.m :=
      hG.val_prod_le_add (hG.le_growth_iterate 10 _) hAux2
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul hBLe le_rfl).trans hEleven)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (hNonzeroCard b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (hParamCard b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨hFew, hgen, -⟩ := hQuotSpec b f₀ I hf₀
    have hac := hWeightPreserved a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := exists_bounded_univariate_relation uniformThetaSelfBound.indep (hFew.2 a ha) halg
    refine ⟨p, hp0, Bounded2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) hpb,
      (algebraMap k uniformThetaSelfBound.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ uniformThetaSelfBound.Z.chartMinors W t e b) =>
      uniformThetaSelfBound.alg_size_of_mem_chart_family hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b hf
    have hFour : 1 ≤ G^[4] uniformThetaSelfBound.m := le_trans (by omega) (hr.trans (hG.le_growth_iterate 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] uniformThetaSelfBound.m + G uniformThetaSelfBound.m ≤ G^[4] uniformThetaSelfBound.m :=
        hG.val_add_le le_rfl (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] uniformThetaSelfBound.m * G^[4] uniformThetaSelfBound.m ≤ G^[5] uniformThetaSelfBound.m :=
        hG.val_prod_le_add (hG.iterate_growth_le_tower (by norm_num) le_rfl) le_rfl
      have h6 : G^[3] uniformThetaSelfBound.m + G^[3] uniformThetaSelfBound.m * G^[4] uniformThetaSelfBound.m ≤ G^[6] uniformThetaSelfBound.m :=
        hG.val_add_le (hG.iterate_growth_le_tower (by norm_num) le_rfl) h5
      have h7 : uniformThetaSelfBound.m * G^[6] uniformThetaSelfBound.m ≤ G^[7] uniformThetaSelfBound.m := hG.val_prod_le_add (hG.le_growth_iterate 6 _) le_rfl
      have hAuxBound : G^[7] uniformThetaSelfBound.m + 1 ≤ G^[11] uniformThetaSelfBound.m :=
        (Nat.add_le_add_right (hG.iterate_growth_le_tower (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.lowerTail _).trans_le (by rw [← Function.iterate_succ_apply' G 10 uniformThetaSelfBound.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) hAuxBound)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul hBLe le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (uniformThetaSelfBound.card_chartMinors_le hG hr hGenusLe t b) ?_) h6)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (hNonzeroCard b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (uniformThetaSelfBound.card_chartMinors_le hG hr hGenusLe t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, hfNe14, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr uniformThetaSelfBound.base_coordinate_ne_zero⟩ (hDet3 o I₀)
        exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 5) (by norm_num) le_rfl)
          (hGrowthAux3.arithmetic.inv2 h)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hsize b hy)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (i := 5) (by norm_num) le_rfl)
          (alg_of_size_div2 hGrowthAux3 _ hFour (hsize b hf) (hsize b f₀.2) hfNe14)
      · exact AlgOfSize2.mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)
          (uniformThetaSelfBound.alg_size_minor_ratio_pow_div_section hG hGrowthAux3 hr hg hc hs hEvalNe50 hB b f₀.2 hfNe14 I)
  · intro φ hApprox hWeightEq4
    have hInvDetVal := NormalizedFunctionField.IsSpecialization.val_ne_zero_and_val_inv2 _ hApprox
      (hFamilyMem3 ⟨o, (hB o).mpr uniformThetaSelfBound.base_coordinate_ne_zero⟩ (hDet3 o I₀)) hInvDetMem hI₀
    refine ⟨fun h => hInvDetVal.1 (congrFun h I₀), fun v b hb => ?_⟩
    have hValZPos : 0 < v (z o) := v.pos uniformThetaSelfBound.base_coordinate_ne_zero
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr hValZPos)
    let hBoundA : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (uniformThetaSelfBound.Z.chartMinors W t e b) (fun f => v (φ.val f)) ⟨_, hDet3 b I₀⟩
    obtain ⟨I₁, -, hISpec2⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I))) ⟨I₀, Finset.mem_univ _⟩
    have hFourthTerm : 0 < v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I₀)) := v.pos hInvDetVal.1
    have hY : 0 < v (φ.val f₀) := hFourthTerm.trans_le (hmax _ (hDet3 b I₀))
    have hX : 0 < v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I₁)) := hFourthTerm.trans_le (hISpec2 _ (Finset.mem_univ _))
    have hfNe14 : f₀ ≠ 0 := fun h => by
      rw [h, ArithmeticCore.V.RationalPoint2.val_zero2, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := hQuotSpec hBoundA ⟨f₀, hf₀⟩ I₁ hfNe14
    have hSA : ∀ a ∈ paramBound hBoundA ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := hApprox.2.2.2 (pull a)
        rw [hWeightPreserved a (hgen a ha)] at h
        exact h
    have hMemS : ∀ a ∈ paramBound hBoundA ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨hBoundA, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfNe14⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) hValZPos.le
    have hZeta : 0 < v (z b / z o) := v.pos (div_ne_zero hzb uniformThetaSelfBound.base_coordinate_ne_zero)
    have hBounded3 := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (hApprox.2.1 _ (hQuotMem2 hBoundA ⟨f₀, hf₀⟩ I₁ hfNe14)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (hWeightEq4 _).1
      · exact hApprox.2.1 _ (hNonzeroFamilyMem hBoundA ⟨f₀, hf₀⟩ hfNe14 hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, hMemS a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (uniformThetaSelfBound.w (ChartVariable.differenceQuotient l hBoundA))) ≤ 1
        rw [(hWeightEq4 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) hZeta.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.mem_and_val_mul (hApprox.2.1 _ (hNonzeroFamilyMem hBoundA ⟨f₀, hf₀⟩ hfNe14 hf)) (hApprox.2.1 _ (hFamilyMem3 hBoundA hf₀))
        rw [div_mul_cancel₀ _ hfNe14] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have hCoordSup : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin uniformThetaSelfBound.Z.n → Fin ω.g) := ⟨I₀⟩
    have hDetSup : ⨆ I, v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I)) = v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I₁)) :=
      le_antisymm (ciSup_le fun I => hISpec2 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (uniformThetaSelfBound.Z.selectedRowDet W I))) (Finite.bddAbove_range _) I₁)
    have hAux5 : chartMinorSup uniformThetaSelfBound.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (uniformThetaSelfBound.Z.chartMinors W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : uniformThetaSelfBound.Z.chartMinors W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := uniformThetaSelfBound.chart_section_ne_zero hs hEvalNe50 hB hBoundA
    have hσ : 0 < v (aeval (fun l => z l / z o) (specialise2 θ qs)) :=
      v.pos (uniformThetaSelfBound.normalized_specialisation_ne_zero hs hEvalNe50)
    have hxK : quot hBoundA f₀ I₁ * uniformThetaSelfBound.w (ChartVariable.sectionRatio hBoundA) * f₀ ^ N = uniformThetaSelfBound.Z.selectedRowDet W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hfNe14)]
    have hMaxBound := hApprox.2.1 _ (hQuotMem2 hBoundA ⟨f₀, hf₀⟩ I₁ hfNe14)
    have hfApprox := hApprox.2.1 _ (hFamilyMem3 hBoundA hf₀)
    have hIntegralAux := hApprox.2.1 _ (hFamilyMem3 hBoundA (hDet3 b I₁))
    have hSqrtPos := hWeightEq4 (ChartVariable.sectionRatio hBoundA)
    have hMinPolyEval : φ.val (quot hBoundA f₀ I₁) * φ.val (uniformThetaSelfBound.w (ChartVariable.sectionRatio hBoundA)) * φ.val f₀ ^ N =
        φ.val (uniformThetaSelfBound.Z.selectedRowDet W I₁) ^ N := by
      rw [← φ.val_pow_of_mem4 hfApprox, ← φ.mem_and_val_mul hMaxBound hSqrtPos.1,
        ← φ.mem_and_val_mul (φ.A.mul_mem hMaxBound hSqrtPos.1) (pow_mem hfApprox N), hxK, φ.val_pow_of_mem4 hIntegralAux]
    have hZetaHeight : chartPoint (B := B) θ qs e z o (ChartVariable.sectionRatio hBoundA) =
        aeval (fun l => z l / z o) (specialise2 θ qs) / (z b / z o) ^ e := rfl
    rw [hSqrtPos.2, hZetaHeight] at hMinPolyEval
    have hrel := congrArg v hMinPolyEval
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (specialise2 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot hBoundA f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] uniformThetaSelfBound.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact hBounded3.2 hna
      · exact hBounded3.1
    rw [hCoordSup, hDetSup, hAux5]
    exact log_bound_of_power_identity hX hY hσ hZeta hrel hQ

end Vojta

end ArithmeticResults.GeneratedCotangent2
