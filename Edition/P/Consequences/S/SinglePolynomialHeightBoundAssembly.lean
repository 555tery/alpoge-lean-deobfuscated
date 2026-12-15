/- Reading edition
Combines bounded lifting, generic frames, homogeneous local heights, radical section
excess and the uniform coset or height estimate to bound a single polynomial.
-/

module
public import P.Consequences.P.PolynomialFamilyHeightBoundAssembly
public import P.Consequences.R.ReducedDivisorHeightTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
open NumberField Height Module MvPolynomial GeneratedCotangent2 ArithmeticCore.V.Vojta

theorem single_polynomial_height_bound {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hT : QuantitativeInputs G) (hG6 : BoundedSpecialisationLifting G)
    (hPIn : BoundedFrameExistence G) (hMainEstimate4 : HomogeneousLocalHeightBound G) (hIM : RadicalSectionExcessBound G)
    (hCos : UniformCosetOrHeightBound G (growthValue G)) : SinglePolynomialHeightBound G' (growthValue G') := by
  intro g k _ _ θ r ι _ ρ hρ ω GroundRelation homogeneous_eq_span_variable_pow hClosed4 hData4 K _ _ o ξ hg hExpandEq s e hs hsS hReductionBound hno
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ : Unit → MvPolynomial (Fin (r + 1)) k, σ = fun _ => s := ⟨_, rfl⟩
  have hσ : ∀ i, (σ i).IsHomogeneous e := fun i => by rw [hSigmaDef]; exact hs
  have hSigmaAux5 : ∀ i, Sized2 g θ (σ i) := fun i => by rw [hSigmaDef]; exact hsS
  have hcard : Fintype.card Unit ≤ g := by
    have := hData4.2.2.2.1
    simp only [Fintype.card_unit]
    omega
  rw [← hSigmaDef] at hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hGrowth9 : Good G := hIndexJ.1
  have hlt : ∀ b, b < G b := (growth_closure_properties_hold G hGrowth9).1
  obtain ⟨hb1, hb2, hBBound, -, hMulLe3, hLeMul, hSeventh2, hbEightVal, hScaleBound40, hConstantCoeffZero, -, -⟩ := bounds2 hIndexJ g 0
  have hLogEq : r + 1 ≤ g := hData4.2.2.2.1
  have hCardLe39 : Fintype.card ι ≤ g := hData4.2.2.1
  have hXiBase : ξ o = 1 := hg.1.2.1
  have hEstimate12 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have hRelBound : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hSeven : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have hComp11 : g + 1 ≤ G^[4] g := hMulLe3
  have hComp10 : g ≤ G^[3] g := hb1.trans hb2
  have hGLe4 : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [hSeven] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hConstantCoeffZero)
  obtain ⟨Φ, T, hΦ₁⟩ := hPIn g k θ r ι ρ hρ ω GroundRelation homogeneous_eq_span_variable_pow hClosed4 hData4 K o ξ hg
  have hΦ : Φ.DataAndLawsOfSize (G^[3] g) (fun _ : Unit => θ) ∅ T := data_and_laws_of_size_mono3 hΦ₁ hb2
  set y := combinedParameters (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' hSigmaPrime3 hσ' using hSigmaAux5
  have hSigmaMem6 : ∀ i, PolynomialOfSize (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := polynomial_of_size_of_sized ⟨σ' i, hSigmaPrime3 i, hσ' i⟩
    exact ⟨p, bounded_mono24 hComp10 hp, he⟩
  obtain ⟨i₀, hi₀⟩ := CodimensionTwoHeightTransfer.exists_aeval_ne_zero_of_witness ω hno hXiBase
  have he : e ≤ g := by
    have hNonzero : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree hNonzero, ← hσ' i₀]
    exact (total_degree_specialise_le2 θ _).trans (hSigmaPrime3 i₀).1
  have hCardLeT : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, hhNonneg2, hPoint4⟩ := exists_point_of_bounded hG6 hData4.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) hCardLeT (by omega)
    (alg_of_size_mono2 (by omega) (alg_of_size_of_bounded_relation hData4.2.1 y))
    (fun l => alg_of_size_mono2 hBBound (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, hErrorBound, hmBound5, hSpec11⟩ := exists_bounded_homogenization o h hh
  rw [hRelBound] at hErrorBound
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have hqPrime2 : Bounded2 (G^[6] g) q' :=
    bounded_mono24 hSeventh2 (bounded_mul11 (bounded_X (some o)) hErrorBound)
  set q : MvPolynomial (Fin (r + 1)) k := specialise2 θ q' with hqDef2
  have hqBound2 : q = X o * specialise2 θ H := by
    simp only [hqDef2, hq', specialise2, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [hqBound2]
    exact (isHomogeneous_X k o).mul (hmBound5 k θ)
  have hEvalQNe2 : aeval ξ q ≠ 0 := by
    rw [hqBound2, map_mul, aeval_X, hXiBase, one_mul, aeval_specialise6, hSpec11 K _ ξ hXiBase]
    exact hhNonneg2
  have hcos := hCos (G^[6] g) k θ r ι Unit ρ hρ ω GroundRelation homogeneous_eq_span_variable_pow hClosed4 (data_of_size_mono hData4 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', hqPrime2, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', bounded_mono24 hGLe4 hqPrime2, rfl⟩, hqhom, hEvalQNe2, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hPenultimateBound, hb12⟩ := bounds2 hIndexJ g (finrank ℚ F)
  have hbc := ω.boundaryCount_nonneg z
  have hL := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hH3 := logHeight_nonneg z
  have hHeightNonneg14 := logHeight_nonneg fun i => aeval z (σ i)
  have hInput5 := HomogeneousGenericPoints.logNumeratorSupport_nonneg z (aeval z s) e
  by_cases hqz : aeval z q = 0
  · have hon : P.On2 fun _ : Unit => q := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold growthValue at h' ⊢
      rw [hSeven] at h'
      have k1_2 : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.boundaryCount2 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' hH3 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hConstantCoeffZero
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hb12
      push_cast at c1 c2
      have k2 : (g : ℝ) * (G^[7] g * ω.boundaryCount2 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.boundaryCount2 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have hLower8 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) hH3
      nlinarith
  · right
    have hzEq : z o ≠ 0 := fun h0 => hqz (by rw [hqBound2]; simp only [map_mul, aeval_X, h0, zero_mul])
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
      exact CodimensionTwoHeightTransfer.aeval_normalized_eq_zero_of_generic ω hρ hg z hzρ hzEq
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzEq)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← hSpec11 F _ x hxo, ← aeval_specialise6]
      intro h0
      exact hxq (by rw [hqBound2, map_mul, h0, mul_zero])
    obtain ⟨hNormLe9, hD, hThetaAux5, hVectorAux2⟩ := hPoint4 F x hspec hxh
    have hD' : HasFiniteFieldModel (G (G^[3] g)) y hNormLe9 := by rw [hEstimate12]; exact hD
    have hmem : ∀ a, AlgOfSize2 (G^[4] g) y a → a ∈ hNormLe9.A := fun a ha => (hD a ha).1
    have hThetaMem : algebraMap k K θ ∈ hNormLe9.A := hmem _ (alg_of_size_mono2 (by omega) (alg_of_size_of_bounded_relation hData4.2.1 y))
    have hXiMem : ∀ l, ξ l ∈ hNormLe9.A := fun l => hmem _ (alg_of_size_mono2 hBBound (hΦ.2.2.2.2.2.2 l).1)
    have hSigmaEval3 : ∀ i, hNormLe9.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (mem_and_val_aeval_specialise hNormLe9 hThetaMem hThetaAux5 ξ hXiMem (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise2 θ (σ' i))) (funext hVectorAux2)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, PolynomialOfSize g (fun _ : Unit => θ) p →
        AlgOfSize2 (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      orthogonalCore.alg_of_size_aeval_coord_ratios hT hGrowth9 hΦ₁ hb (polynomial_of_size_mono hb1 hp)
    have hEvalNe14 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [hXiBase]; exact one_ne_zero) _ (polynomial_of_size_of_sized ⟨σ' i₀, hSigmaPrime3 i₀, hσ' i₀⟩)
      have hXi : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [hXiBase, div_one]
      rw [hXi] at hs
      rw [← hSigmaEval3]
      exact (hD _ (alg_of_size_mono2 hBBound hs)).2 hi₀
    have hRecover : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ hNormLe9.A ∧ hNormLe9.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have hXiAux2 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨hXiAux2, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ hNormLe9.A := hmem _ (by rw [← hEstimate12]; exact orthogonalCore.alg_of_size_coord_ratio2 hT hΦ hXiAux2 l)
      refine ⟨hA, ?_⟩
      have hm := CodimensionTwoHeightTransfer.mem_and_val_mul hNormLe9 hA (hXiMem b)
      rw [div_mul_cancel₀ _ hXiAux2, hVectorAux2, hVectorAux2] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have hEvalVal : ∀ b, x b ≠ 0 → ∀ i, hNormLe9.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := hRecover b hxb
      rw [← hσ' i, (mem_and_val_aeval_specialise hNormLe9 hThetaMem hThetaAux5 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise2 θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, netParams, hT₀, hS, hsplit⟩ := CodimensionTwoHeightTransfer.logHeight_eq_sum_local_terms ω σ hσ x hxo i₀ hEvalNe14
    have hMain7 := hMainEstimate4 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ hExpandEq Unit σ e hσ (hcard.trans hComp10) hSigmaMem6
      hno F hNormLe9 hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzEq)
    have hFactor23 : ω.boundaryCount2 x = ω.boundaryCount2 z := by
      rw [hxs]
      exact CodimensionTwoHeightTransfer.boundaryCount_smul ω z (inv_ne_zero hzEq)
    have hMinBound : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.boundaryCount2 z := by
      have h := LocalHeightEstimates.sum_log_norm_le_boundary_count ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← hFactor23]
      exact e1.symm.le.trans (by convert h)
    simp only [placeLogHeightRatioSum, importedLogForms.localHeightAllowance, hVectorAux2, hSigmaEval3, hThetaAux5, hEstimate12, Fintype.sum_unique] at hMain7
    rw [hhx, hFactor23] at hMain7
    rw [hhx, logHeight_eq_zero_of_subsingleton (fun i : Unit => aeval x (σ i))] at hsplit
    set ExpansionTermIndex : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have hB3 : ∀ w ∈ S, netParams w ∈ ExpansionTermIndex := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    have hs0 : aeval ξ s ≠ 0 := by rw [hSigmaDef] at hi₀; exact hi₀
    set ExistenceStatement : ℝ := ω.localHeightAllowance G (G^[3] g) (fun _ : Unit => hNormLe9.val (algebraMap k K θ)) fun l => hNormLe9.val (ξ l) with hMulTZeroEqHalf
    have hint : ∀ b ∈ ExpansionTermIndex, ∑ w ∈ S.filter (fun w => netParams w = b),
        (-Real.log (⨆ i, w (aeval (fun l => x l / x (netParams w)) (σ i))) -
          Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ExistenceStatement := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨hXiAux2, hc⟩ := hRecover b hxb
      have hsb : aeval (fun l => ξ l / ξ b) s ≠ 0 := by
        have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
          funext l
          simp [div_eq_inv_mul]
        rw [this, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 hs]
        exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hXiAux2)) hs0
      have hsMem : PolynomialOfSize (G^[3] g) (fun _ : Unit => θ) s := by have := hSigmaMem6 (); rwa [hSigmaDef] at this
      have hI := hIM (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ hXiAux2 s hsMem hsb (hReductionBound b hΛ hXiAux2)
        F hNormLe9 hD' (S.filter fun w => netParams w = b)
        (fun w hw l => by
          obtain ⟨hwAux4, hWeightLeFour⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← hWeightLeFour]
          exact (hS w hwAux4).2.2.1 l)
      have hCardCast2 := hEvalVal b hxb ()
      simp only [hSigmaDef] at hCardCast2
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [hSigmaDef, ciSup_const, hCardCast2]
    have hSumAux5 : ∑ w ∈ S, (-Real.log (⨆ i, w (aeval (fun l => x l / x (netParams w)) (σ i))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ (r + 1) * ExistenceStatement := by
      rw [← Finset.sum_fiberwise_of_maps_to hB3]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hHeightAux19 : 0 ≤ ExistenceStatement := by
        have a1 := logHeight_nonneg (fun l => hNormLe9.val (ξ l))
        have a2 := ω.boundaryCount_nonneg (fun l => hNormLe9.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (hNormLe9.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := importedLogForms.one_le_one_add_log_abs_discr2 F
        simp only [hMulTZeroEqHalf, importedLogForms.localHeightAllowance]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have hCard9 : (ExpansionTermIndex.card : ℝ) ≤ r + 1 := by
        have : ExpansionTermIndex.card ≤ r + 1 := (Finset.card_le_univ ExpansionTermIndex).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hCard9 hHeightAux19
    have hHeightEq9 : ExistenceStatement = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.boundaryCount2 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [hMulTZeroEqHalf, importedLogForms.localHeightAllowance, hVectorAux2, hThetaAux5, hEstimate12, Fintype.sum_unique]
      rw [hhx, hFactor23]
    rw [hHeightEq9] at hSumAux5
    have hAtomCount2 : aeval z s ≠ 0 := by
      intro h0
      apply hEvalNe14
      rw [hSigmaDef, hxs, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 hs, h0, mul_zero]
    have hlt : ∀ w ∈ S, w (aeval z s) < w (z (netParams w)) ^ e := by
      intro w hw
      obtain ⟨-, h2, -, h4⟩ := hS w hw
      simp only [hSigmaDef, ciSup_const] at h4
      have hzb : z (netParams w) ≠ 0 := fun h0 => h2 (by rw [hx]; simp [h0])
      have heq : (fun l => x l / x (netParams w)) = (z (netParams w))⁻¹ • z := by
        rw [hx]
        funext l
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [heq, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 hs, map_mul, map_pow, map_inv₀, inv_pow,
        inv_mul_lt_iff₀ (pow_pos ((FinitePlace.pos_iff).2 hzb) e), mul_one] at h4
      exact h4
    have hzLeS := HomogeneousGenericPoints.sum_log_norm_le_log_numerator_support z hAtomCount2 e S netParams hlt
    have hs2 := Finset.sum_sub_distrib (s := S) (fun w => -Real.log (⨆ i, w (aeval (fun l => x l / x (netParams w)) (σ i))))
      (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    exact height_bound_of_split_estimates (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (TaggedIndex := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := growthValue G' g (finrank ℚ F)) (d := finrank ℚ F) hLogEq hLeMul hScaleBound40 (by unfold growthValue; exact hPenultimateBound) hH3 hbc hL
      (log_height_algebra_map_le_of_bounded_root hT hData4.2.1 F) (zero_le_logHeight₁ _) hMinBound hMain7 hSumAux5 (by rw [hs2]; linarith)

end ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
