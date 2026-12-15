/- Reading edition
Bounds the distance between two complex roots of a squarefree integer polynomial by an
exponential constant times a power of the radical of leading coefficient times
discriminant, yielding the complex bound reduction.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace complex_bound_reduction

lemma finite_place_int_cast_le_one7 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have hWitness : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact hWitness.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma radical_pos2 (m : ℤ) : 0 < radical3 m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma exists_root_factorization_of_splits {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, IsRootFactorization f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have hdeg : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← hdeg, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold IsRootFactorization
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma exists_embedding_root_eq {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : IsRootFactorization f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨hNonzero, hRealization⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact hNonzero (Polynomial.map_zero _)
  have hMapEq12 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, hMapEq12, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at hRealization
  rcases mul_eq_zero.mp hRealization with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (hDeg5 : DiscrRootFormula) (hPairSumEq2 : FinitePlaceFacts)
    (ε importedConstantZero : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (hDivEq2 : ∀ (hFixedSmul : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      hFixedSmul.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        diffHeight2 α / finrank ℚ E ≤
          (1 + ε) * (primeSum2 {w | ¬ HasGoodReductionAt4 hFixedSmul w} + Real.log |(NumberField.discr ℚ : ℝ)|) + importedConstantZero)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), IsRootFactorization f α →
      w (q : E) ≤ absoluteDiameter w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (hConstReduction hProductReduction : ℂ) (hLt : hConstReduction ∈ f.rootSet ℂ)
    (hz2 : hProductReduction ∈ f.rootSet ℂ) :
    ‖hConstReduction - hProductReduction‖ ≤ Real.exp importedConstantZero * radical3 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have hMemRadical := radical_pos2 (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (hConstReduction - hProductReduction)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hMemRadical _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp hLt).1 (Polynomial.map_zero _)
  have hNonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfNeZero2
  have hAddOneLeExp2 : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := exists_root_factorization_of_splits f hs
  have hCastInj2 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have hInjAlg : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, hDBound3⟩ := hDeg5 ℤ E f f.natDegree α hfNeZero2 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with hMonic71
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ hCastInj2] at hDBound3
    exact hD hDBound3
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra hNonzero
    apply hP
    rcases lt_or_gt_of_ne hNonzero with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set hFixedSmul : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with hFactor21
  have hQAux5 : hFixedSmul.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [hNonneg]
    rw [hFactor21, Polynomial.map_mul, map_C, Polynomial.map_map, hAddOneLeExp2, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : hFixedSmul.Monic := by
    rw [Monic.def, hFactor21, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [hNonneg]
  have hMonicRel : IsRootFactorization hFixedSmul α := by
    rw [IsRootFactorization, hmonic.leadingCoeff, map_one, C_1, one_mul, hQAux5]
  obtain ⟨-, hQP⟩ := hDeg5 ℚ E hFixedSmul f.natDegree α hmonic.ne_zero hMonicRel
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have hDiscrEq2 : hFixedSmul.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply hInjAlg
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using hDBound3.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero hNonneg hD
  obtain ⟨hTfin, hLogSumBound9⟩ := hPairSumEq2.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ HasGoodReductionAt4 hFixedSmul w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (finite_place_int_cast_le_one7 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := finite_place_int_cast_le_one7 w f.leadingCoeff
    have hb := finite_place_int_cast_le_one7 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have hNonneg6 : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, hFixedSmul, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [hFactor21, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using finite_place_int_cast_le_one7 w (f.coeff i)
    · have h2 := congrArg w hDiscrEq2
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have hBadCard : primeSum2 {w : FinitePlace ℚ | ¬ HasGoodReductionAt4 hFixedSmul w} ≤
      Real.log (radical3 (f.leadingCoeff * f.discr)) := by
    rw [← hLogSumBound9]
    exact (hPairSumEq2.1 ℚ _ _).2 hTfin hsub
  have hRes3 := hDivEq2 hFixedSmul α hinj hQAux5
  rw [NumberField.discr_rat] at hRes3
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at hRes3
  have hLogHLe : diffHeight2 α / finrank ℚ E ≤
      (1 + ε) * Real.log (radical3 (f.leadingCoeff * f.discr)) + importedConstantZero := by
    have : (1 + ε) * primeSum2 {w : FinitePlace ℚ | ¬ HasGoodReductionAt4 hFixedSmul w} ≤
        (1 + ε) * Real.log (radical3 (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left hBadCard (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : diffHeight2 α = Real.log (mulHeight x) := rfl
  have hKey2 : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖hConstReduction - hProductReduction‖ := by
    intro v
    obtain ⟨i, hi⟩ := exists_embedding_root_eq f α hα v.embedding hConstReduction hLt
    obtain ⟨j, hj⟩ := exists_embedding_root_eq f α hα v.embedding hProductReduction hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := hKey2 v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have hqAux6 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, hqAux6, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have hHeightEq3 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero hqAux6), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at hHeightEq3
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have hInnerEq : absoluteDiameter w.1 α = w (x p) := hp.symm
    rw [hInnerEq] at hwq
    have hPosVal2 : 0 < w (q : E) := w.1.pos hqAux6
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ hPosVal2, mul_one]
    exact hwq
  have hSup4 : (‖hConstReduction - hProductReduction‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := hKey2 v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have hMainBound : (‖hConstReduction - hProductReduction‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [hHeightEq3]
    refine hSup4.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have hNLeReal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hQPos2 : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have hlog := Real.log_le_log (by positivity) hMainBound
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) hQPos2.ne', Real.log_pow] at hlog
  rw [hdiff, div_le_iff₀ hn] at hLogHLe
  set L := Real.log (radical3 (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + importedConstantZero with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖hConstReduction - hProductReduction‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖hConstReduction - hProductReduction‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ hNLeReal.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 hNLeReal
  rw [Real.rpow_def_of_pos hMemRadical, Real.rpow_def_of_pos hQPos2, ← Real.exp_add, ← Real.exp_add]
  calc ‖hConstReduction - hProductReduction‖ = Real.exp (Real.log ‖hConstReduction - hProductReduction‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end complex_bound_reduction


theorem complex_bound_reduction : ComplexBoundReduction := by
  intro hDeg5 hPairSumEq2 hDivEq2 d ε hε
  obtain ⟨importedConstantZero, hB0⟩ := hDivEq2 d 1 ε hε
  refine ⟨Real.exp importedConstantZero, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw hConstReduction hLt hProductReduction hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact complex_bound_reduction.bound hDeg5 hPairSumEq2 ε importedConstantZero hε f N q
    (fun hFixedSmul α => hB0 ℚ E (by simp) hFixedSmul α) hD hN hq (hw E) hs hConstReduction hProductReduction hLt hz2

end ArithmeticCore.MilnorWood2.ArithmeticModel
