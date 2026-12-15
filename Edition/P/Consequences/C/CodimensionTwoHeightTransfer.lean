/- Reading edition
Shows that a valuation derivative witness forces some polynomial to have nonzero
evaluation and combines the supplied hypotheses to establish the codimension two height
transfer.
-/

module
public import P.Consequences.G.GenericFramesAndBaseLocusDimension
public import P.Consequences.S.SpecializationWithInvertedDenominator
public import P.Consequences.L.LocalDecompositionOfHeightDefect
public import P.Consequences.A.ArithmeticSmallnessClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

namespace CodimensionTwoHeightTransfer
variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

theorem exists_aeval_ne_zero_of_witness (ω : importedLogForms ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.HasValuationDerivativeWitness o ξ σ)
    (hXiBase : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [hXiBase]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [hXiBase, div_one]
  have hFoldZero : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, hFoldZero, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end CodimensionTwoHeightTransfer

open CodimensionTwoHeightTransfer in
theorem codimension_two_height_transfer : CodimensionTwoHeightTransfer := by
  intro hReductionInput6 hMainEstimate4 hInt hCos k _ _ r ι _ ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K _ _ o ξ hg ι' _ σ e hσ hKey17 hno ε hε
  classical
  obtain ⟨Φ⟩ := hReductionInput6 k r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K o ξ hg
  obtain ⟨N, hPs⟩ := hMainEstimate4 k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let lowDegree : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ lowDegree, ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ homogeneous_eq_span_variable_pow b hb1 hb2 ι' σ (trdeg_add_two_le_frame_size ω hρ hg.1 Φ hKey17 hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (importedLogForms.Small2.sum2 lowDegree hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose complementDigitSum hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := exists_aeval_ne_zero_of_witness ω hno hg.1.2.1
  choose FourVertex isChartPlace hFinMod hQAux hDenomNeZero6 hNatDegEq using fun g : K => exists_int_matrix_multiple (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ lowDegree, X b) * σ i₀ * ∏ g ∈ 𝒢, FourVertex g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ lowDegree, 1 + e + ∑ g ∈ 𝒢, hFinMod g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => hQAux g)
  have hEvalQNe2 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => hDenomNeZero6 g)
  obtain ⟨BigradedExtensionSystem, Reduction4, hc⟩ := hCos k r ι Unit ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |BigradedExtensionSystem|, fun d => |complementDigitSum d| + e * |Reduction4 d|, hqhom, hEvalQNe2, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.boundaryCount_nonneg z
  have hD := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hh := logHeight_nonneg z
  have hHeightNonneg14 := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hBoundaryLeAbs : A₀ * ω.boundaryCount2 z ≤ |A₀| * ω.boundaryCount2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : complementDigitSum (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |complementDigitSum (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hTermNonneg20 : 0 ≤ (e : ℝ) * |BigradedExtensionSystem| * ω.boundaryCount2 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have hReductionPos2 : 0 ≤ (e : ℝ) * |Reduction4 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have hAZeroNonneg2 : 0 ≤ |A₀| * ω.boundaryCount2 z := mul_nonneg (abs_nonneg _) hbc
  have hNBound : 0 ≤ (N : ℝ) * ω.boundaryCount2 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have hCNonneg : 0 ≤ |complementDigitSum (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have hHeightAux : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.On2 fun _ : Unit => q := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : BigradedExtensionSystem * ω.boundaryCount2 z ≤ |BigradedExtensionSystem| * ω.boundaryCount2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : Reduction4 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |Reduction4 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|BigradedExtensionSystem| * ω.boundaryCount2 z + |Reduction4 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have hzEq : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (importedLogForms.RationalPoint2.Has2.satisfies_equations hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self hzEq
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact aeval_normalized_eq_zero_of_generic ω hρ hg z hzρ hzEq
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aeval_smul_of_isHomogeneous7 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzEq)) hqz
    obtain ⟨hNormLe9, hProduct, hpAux2⟩ := exists_point_of_specialization_ne ξ x hspec q hxq
    have hXiMemVal : ∀ l, ξ l ∈ hNormLe9.A ∧ hNormLe9.val (ξ l) = x l := fun l => by simpa using hpAux2 (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ hNormLe9.A ∧ hNormLe9.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using hpAux2 (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ hNormLe9.A := fun p => (hpAux2 p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ hNormLe9.A := fun a ha => inv_aeval_mem_of_dvd hNormLe9 ξ hA hProduct ha hEvalQNe2
    have hRecover : ∀ b ∈ lowDegree, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ hNormLe9.A ∧
        hNormLe9.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have hXiAux2 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ hNormLe9.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have hValPInv : hNormLe9.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [val_inv6 hNormLe9 (hXiMemVal b).1 hinv hXiAux2, (hXiMemVal b).2]
      have hy : ∀ l, ξ l / ξ b ∈ hNormLe9.A ∧ hNormLe9.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact hNormLe9.A.mul_mem (hXiMemVal l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, mem_and_val_mul hNormLe9 (hXiMemVal l).1 hinv, (hXiMemVal l).2, hValPInv, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := aeval_mem_and_val_aeval3 hNormLe9 hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have hFamilyMem4 : ∀ g ∈ 𝒢, g ∈ hNormLe9.A := fun g hg' => by
      have hinv := hdvd (FourVertex g) ((Finset.dvd_prod_of_mem FourVertex hg').mul_left _)
      have : g = aeval ξ (isChartPlace g) * (aeval ξ (FourVertex g))⁻¹ := by rw [← hNatDegEq g, mul_inv_cancel_right₀ (hDenomNeZero6 g)]
      rw [this]
      exact hNormLe9.A.mul_mem (hA _) hinv
    have hEvalNe14 : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := logHeight_eq_sum_local_terms ω σ hσ x hxo i₀ hEvalNe14
    have hB3 : ∀ w ∈ S, c w ∈ lowDegree := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have hBoundAux4 : ∀ b ∈ lowDegree, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (hNormLe9.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨hwAux4, hWeightLeFour⟩ := Finset.mem_filter.1 hw
      have := (hRecover b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← hWeightLeFour]
      exact (hS w hwAux4).2.2.1 l
    have hXiVal : ∀ l, hNormLe9.val (ξ l) = x l := fun l => (hXiMemVal l).2
    have hSigmaEval3 : ∀ i, hNormLe9.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (hpAux2 (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (hNormLe9.val (ξ l))) ^ e / ⨆ i, v (hNormLe9.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (hNormLe9.val (ξ l))) ^ e / ⨆ i, w (hNormLe9.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [hXiVal, hSigmaEval3, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let overlapToInverseChart : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (hNormLe9.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ lowDegree, overlapToInverseChart b := by
      rw [← Finset.sum_fiberwise_of_maps_to hB3]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have hWeightLeFour := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (hRecover b hb p).2
      rw [hWeightLeFour]
      simp only [hcb]
    have hMainBound := hC (finrank ℚ F) F rfl hNormLe9 hFamilyMem4 (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨overlapToInverseChart, fun b hb => ⟨_, hBoundAux4 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have hXiValEq : (fun l => hNormLe9.val (ξ l)) = x := funext hXiVal
    rw [hXiValEq] at hMainBound
    have hMinBound : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.boundaryCount2 x := by
      have h := LocalHeightEstimates.sum_log_norm_le_boundary_count ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzEq)
    have hHeightEq8 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, aeval_smul_of_isHomogeneous7 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero hzEq))
    have hFactor23 : ω.boundaryCount2 x = ω.boundaryCount2 z := by
      rw [hxs]
      exact boundaryCount_smul ω z (inv_ne_zero hzEq)
    rw [hhx, hFactor23] at hMainBound
    rw [hhx, hHeightEq8] at hsplit
    rw [hFactor23] at hMinBound
    have hNAux : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.boundaryCount2 z :=
      mul_le_mul_of_nonneg_left hMinBound (Nat.cast_nonneg _)
    nlinarith

end ArithmeticResults.LogCotangent2
