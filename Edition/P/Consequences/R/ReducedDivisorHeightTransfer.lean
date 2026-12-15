/- Reading edition
Establishes nonnegativity of logarithmic numerator support and combines the supplied
arithmetic and multiplicity hypotheses to obtain the reduced divisor height transfer.
-/

module
public import P.Consequences.C.CodimensionTwoHeightTransfer
public import P.Consequences.F.FinitePlaceNumeratorSupportBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2

namespace HomogeneousGenericPoints

theorem logNumeratorSupport_nonneg {F : Type} [Field F] [NumberField F] {r : ℕ} (z : Fin (r + 1) → F) (t : F) (e : ℕ) :
    0 ≤ logCoordinateRadical z t e :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

end HomogeneousGenericPoints

open CodimensionTwoHeightTransfer HomogeneousGenericPoints in
theorem reduced_divisor_height_transfer : HomogeneousGenericPoints := by
  intro hReductionInput6 hMainEstimate4 hMul hCos k _ _ r ι _ ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K _ _ o ξ hg s e hs hReductionBound hno ε hε
  classical
  obtain ⟨Φ⟩ := hReductionInput6 k r ι ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 K o ξ hg
  obtain ⟨N, hPs⟩ := hMainEstimate4 k r ι ρ hρ ω K o ξ Φ Unit (fun _ => s) e (fun _ => hs) hno
  obtain ⟨-, hs0⟩ := exists_aeval_ne_zero_of_witness ω hno hg.1.2.1
  let lowDegree : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ lowDegree, ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    have hsb : aeval (fun l => ξ l / ξ b) s ≠ 0 := by
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aeval_smul_of_isHomogeneous7 hs]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb2)) hs0
    exact hMul k r ι ρ hρ ω K o ξ Φ homogeneous_eq_span_variable_pow b hb1 hb2 s hsb (hReductionBound b hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (importedLogForms.Small2.sum2 lowDegree hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose complementDigitSum hC using h𝒢
  choose FourVertex isChartPlace hFinMod hQAux hDenomNeZero6 hNatDegEq using fun g : K => exists_int_matrix_multiple (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ lowDegree, X b) * s * ∏ g ∈ 𝒢, FourVertex g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ lowDegree, 1 + e + ∑ g ∈ 𝒢, hFinMod g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul hs).mul
      (IsHomogeneous.prod _ _ _ fun g _ => hQAux g)
  have hEvalQNe2 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hs0)
      (Finset.prod_ne_zero_iff.2 fun g _ => hDenomNeZero6 g)
  obtain ⟨BigradedExtensionSystem, Reduction4, hc⟩ := hCos k r ι Unit ρ hρ ω G homogeneous_eq_span_variable_pow hClosed4 (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |BigradedExtensionSystem|, fun d => |complementDigitSum d| + e * |Reduction4 d|, hqhom, hEvalQNe2, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.boundaryCount_nonneg z
  have hD := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hh := logHeight_nonneg z
  have hInput5 := logNumeratorSupport_nonneg z (aeval z s) e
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
    have hAtomCount2 : aeval z s ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, h0, mul_zero, zero_mul])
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
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right s).mul_right _)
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
    have hConstXs : aeval x s ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := logHeight_eq_sum_local_terms ω (fun _ : Unit => s) (fun _ => hs) x hxo () hConstXs
    simp only [ciSup_const] at hS hsplit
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
    have hlt : ∀ w ∈ S, w (aeval z s) < w (z (c w)) ^ e := by
      intro w hw
      obtain ⟨-, h2, -, h4⟩ := hS w hw
      have hzb : z (c w) ≠ 0 := fun h0 => h2 (by rw [hx]; simp [h0])
      have heq : (fun l => x l / x (c w)) = (z (c w))⁻¹ • z := by
        rw [hx]
        funext l
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [heq, aeval_smul_of_isHomogeneous7 hs, map_mul, map_pow, map_inv₀, inv_pow,
        inv_mul_lt_iff₀ (pow_pos ((FinitePlace.pos_iff).2 hzb) e), mul_one] at h4
      exact h4
    have hXiVal : ∀ l, hNormLe9.val (ξ l) = x l := fun l => (hXiMemVal l).2
    have hcAux3 : hNormLe9.val (aeval ξ s) = aeval x s := (hpAux2 s).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / v (aeval x s)) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / w (aeval x s)) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (hNormLe9.val (ξ l))) ^ e /
          ⨆ i : Unit, v (hNormLe9.val (aeval ξ ((fun _ => s) i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (hNormLe9.val (ξ l))) ^ e / ⨆ i : Unit, w (hNormLe9.val (aeval ξ ((fun _ => s) i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [hXiVal, hcAux3, ciSup_const, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let overlapToInverseChart : Fin (r + 1) → ℝ := fun b => ∑ w ∈ S.filter (fun w => c w = b),
      (-Real.log (w (hNormLe9.val (aeval (fun l => ξ l / ξ b) s))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    have ht₂ : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ b ∈ lowDegree, overlapToInverseChart b := by
      rw [← Finset.sum_fiberwise_of_maps_to hB3]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have hWeightLeFour := (Finset.mem_filter.1 hw).2
      rw [hWeightLeFour, (hRecover b hb s).2]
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
    have hzLeS := sum_log_norm_le_log_numerator_support z hAtomCount2 e S c hlt
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzEq)
    have hFactor23 : ω.boundaryCount2 x = ω.boundaryCount2 z := by
      rw [hxs]
      exact boundaryCount_smul ω z (inv_ne_zero hzEq)
    rw [logHeight_eq_zero_of_subsingleton (fun _ : Unit => aeval x s), hhx] at hsplit
    rw [hhx, hFactor23] at hMainBound
    rw [hFactor23] at hMinBound
    have hNAux : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.boundaryCount2 z :=
      mul_le_mul_of_nonneg_left hMinBound (Nat.cast_nonneg _)
    have hs2 : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ w ∈ S, -Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Finset.sum_sub_distrib _ _
    nlinarith

end ArithmeticResults.LogCotangent2
