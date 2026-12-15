/- Reading edition
Constructs auxiliary data from height and sum bounds. Combines Bezout identities with
height bounds and a weighted rescaling estimate to establish the finite place auxiliary
existence statement with an explicit constant.
-/

module
public import P.Roth.F.FinitePlaceGroupingAndIdealBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore

theorem finite_place_auxiliary_existence (hExistsMultiplier : BoundedComplementaryProductRepresentation) (hTS :
    WeightedExponentRescalingBound) : FinitePlaceLiftExistence kappa26_2 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T fF y _hy a J hJ hValAux hValCondition hValEq hSubseq hSeqBound hBound
  have hN1 : 1 ≤ N := by omega
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hTwoLeNReal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hTwoLeKappa : 2 ≤ baseScale3 N t := two_le_levelBase hN1
  obtain ⟨v₀⟩ := nonempty_finitePlace (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (fF v₀).elim0)
  have hNormGtOne : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (hNormGtOne v).le
  have hAbsNormEq : ∀ g, (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => placeMultiIndex N q t hN1 fF a v = g), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ exponentDivisor (baseScale3 N t) (a v) := by
    intro g
    simp only [placeClassIdeal, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have hAbsNormPos : ∀ g, (0 : ℝ) < Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) := by
    intro g
    rw [hAbsNormEq]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [hNormGtOne v]) _
  have hOneLeAbsNorm : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) := by
    intro g
    have h : 0 < Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) := by exact_mod_cast hAbsNormPos g
    exact_mod_cast h
  have hIdealNeBot : ∀ g, placeClassIdeal N q t hN1 T fF a g ≠ ⊥ := by
    intro g h
    have h1 := hAbsNormPos g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have hLog2 : ∀ g, Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) = ∑ v ∈ T.filter (fun v =>
      placeMultiIndex N q t hN1 fF a v = g),
      (exponentDivisor (baseScale3 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [hAbsNormEq, Real.log_prod (fun v _ => (pow_pos (by linarith [hNormGtOne v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have hValLeSum : ∀ v ∈ T, (exponentDivisor (baseScale3 N t) (a v) : ℝ) ≤ ((∑ i, a v i : ℕ) : ℝ) := fun v hWitness => by
    have h2 := hValAux v hWitness
    exact_mod_cast (exponent_rescaling_bounds N (baseScale3 N t) (a v) hTwoLeKappa).2.2.2 (by omega)
  have hUSum : ∑ g, Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) ≤ 6 * (d : ℝ) * N * J := by
    calc ∑ g, Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) = ∑ v ∈ T,
          (exponentDivisor (baseScale3 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
          simp_rw [hLog2]
          exact Finset.sum_fiberwise T (placeMultiIndex N q t hN1 fF a) _
      _ ≤ finiteExponentSum T a := Finset.sum_le_sum fun v hWitness => mul_le_mul_of_nonneg_right (hValLeSum v hWitness) (hlg v)
      _ ≤ _ := hValEq
  have hLogNorm2 : ∀ g, Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) ≤ 6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (hOneLeAbsNorm g')) (Finset.mem_univ g)).trans hUSum
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have hOneLeMax : 1 ≤ matrixFamilyHouse B := le_max_left _ _
  have hLogMaxNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg hOneLeMax
  have hH : matrixDiscriminantHeight B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixFamilyHouse B) := rfl
  have hOneLeH : 1 ≤ matrixDiscriminantHeight B := by rw [hH]; linarith
  have hS0 : 0 ≤ discriminantHeightBound F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSLe : discriminantHeightBound F d ≤ discriminantHeightConstant d * matrixDiscriminantHeight B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have hJNonneg : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hBound
  have hNatBounds : ∀ X Y : ℕ, X ≤ 2 + controlCount N q t * d + (d + 2) * maxExponent2 N q t * controlCount N q t +
      maxExponent2 N q t * controlCount N q t * d + controlCount N q t + rankBound2 N t * controlCount N q t * d + rankBound2 N t * d →
      Y ≤ N + 1 → discriminantHeightConstant d * X + Y ≤ kappa26_2 N q d t u := by
    intro X Y hX hY
    unfold kappa26_2
    have := Nat.mul_le_mul_left (discriminantHeightConstant d) hX
    omega
  have hKappaBound : ∀ X Y : ℕ, discriminantHeightConstant d * X + Y ≤ kappa26_2 N q d t u →
      (X : ℝ) * discriminantHeightBound F d + Y * matrixDiscriminantHeight B ≤ (kappa26_2 N q d t u :
          ℝ) * matrixDiscriminantHeight B := by
    intro X Y h
    have h1 : ((discriminantHeightConstant d * X + Y : ℕ) : ℝ) * matrixDiscriminantHeight B ≤ (kappa26_2 N q d t u :
        ℝ) * matrixDiscriminantHeight B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * discriminantHeightBound F d ≤ X * (discriminantHeightConstant d * matrixDiscriminantHeight B) :=
        mul_le_mul_of_nonneg_left hSLe (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have hSLeJ : discriminantHeightBound F d ≤ J := by
    have h := hKappaBound 1 0 (hNatBounds 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ placeClassIdeal N q t hN1 T fF a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (discriminantHeightBound F d) * (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
    fun g => small_ideal_element d F hd (placeClassIdeal N q t hN1 T fF a g) (hIdealNeBot g)
  choose upperUnit hFormula2 huNeZero huLeft using hsg
  have hIdealFactor : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {upperUnit g} = placeClassIdeal N q t hN1 T fF a g * m := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (placeClassIdeal N q t hN1 T fF a g)).mpr (hFormula2 g))
  choose m hm using hIdealFactor
  have hMNeBot : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact huNeZero g h1
  have hNormMPos : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => hMNeBot g (Ideal.absNorm_eq_zero_iff.mp h)
  have hOneLeNormM : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast hNormMPos g
  obtain ⟨M, hMDef⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have hMPos : 0 < M := by
    rw [hMDef]
    exact Finset.prod_pos fun g _ => by exact_mod_cast hNormMPos g
  have hMDvdSpan : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (hMDvdSpan g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [hMDef]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (upperUnit g) : ℝ)| = (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) :
      ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (upperUnit g)).natAbs : ℝ) = |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have hHeightUpper2 : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ discriminantHeightBound F d +
      Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (discriminantHeightBound F d) * (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g) : ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0) (Real.one_le_rpow (hOneLeAbsNorm g) (by positivity))
    refine (logHouse_le_log_of_norm_le (upperUnit g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact huLeft g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (hAbsNormPos g) _).ne', Real.log_exp,
        Real.log_rpow (hAbsNormPos g)]
      ring
  have hHeightBound : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ discriminantHeightBound F d + 6 * N * J := by
    intro g
    have h1 := hHeightUpper2 g
    have h2 : Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hLogNorm2 g]
    linarith
  have hSumUpperUnitBound : ∑ g, HeightElimination.logHouse (upperUnit g) ≤ controlCount N q t *
      discriminantHeightBound F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hUSum]
    calc ∑ g, HeightElimination.logHouse (upperUnit g) ≤ ∑ g, (discriminantHeightBound F d + Real.log
        (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) / d) :=
          Finset.sum_le_sum fun g _ => hHeightUpper2 g
      _ = controlCount N q t * discriminantHeightBound F d + (∑ g, Real.log (Ideal.absNorm
          (placeClassIdeal N q t hN1 T fF a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_matrixMultiIndex, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have hLogNormMLe : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * discriminantHeightBound F d := by
    intro g
    have h1 := (norm_and_place_logHouse_bounds d F hd (upperUnit g)).1
    have hpos : 0 < |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (hAbsNormPos g) (by linarith [hOneLeNormM g])
    have h2 : Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| ≤ integerLogHeight (Algebra.norm ℤ (upperUnit g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (hAbsNormPos g).ne' (by linarith [hOneLeNormM g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (hHeightUpper2 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (discriminantHeightBound F d + Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) / d) =
        d * discriminantHeightBound F d + Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) := by
      field_simp
    linarith
  have hLogMBound : Real.log (M : ℝ) ≤ controlCount N q t * d * discriminantHeightBound F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [hMDef, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (hNormMPos g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : ControlIndex N q (rankBound2 N t), (d : ℝ) * discriminantHeightBound F d :=
          Finset.sum_le_sum fun g _ => hLogNormMLe g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_matrixMultiIndex, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have hLogHeight : integerLogHeight M = Real.log M := by
    unfold integerLogHeight
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : ControlIndex N q (rankBound2 N t)) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ rankBound2 N t * ∑ j, B g.1 i j * y b j = upperUnit g ^ (g.2 i : ℕ) * z := by
    intro g i b
    have hU5 : placeClassIdeal N q t hN1 T fF a g ^ (g.2 i : ℕ) ∣ Ideal.span {∑ j, B g.1 i j * y b j} := by
      unfold placeClassIdeal
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ hNe
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          hNe ((FinitePlace.maximalIdeal_inj v v').mp (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v hWitness
        obtain ⟨hVMem, hVProp⟩ := Finset.mem_filter.mp hWitness
        apply maximalIdeal_pow_dvd_of_place_le
        have hf : fF v = g.1 := by rw [← hVProp]; rfl
        have he : (g.2 i : ℕ) = reducedExponent (baseScale3 N t) (a v) i := by rw [← hVProp]; rfl
        have h1 := hSubseq v hVMem i b
        rw [hf] at h1
        have hCast3 : blockMatrixRow B g.1 i (fun j => ((y b j : 𝓞 F) : F)) = ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) := by
          simp only [blockMatrixRow, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [hCast3] at h1
        have hValMulLe : exponentDivisor (baseScale3 N t) (a v) * (g.2 i : ℕ) ≤ a v i := by
          rw [he]
          exact Nat.mul_div_le (a v i) _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [hNormGtOne v]) _) (pow_le_pow_right₀ (hNormGtOne v).le hValMulLe))
    have hMPowDvdSpan : m g ^ (g.2 i : ℕ) ∣ Ideal.span {(M : 𝓞 F) ^ rankBound2 N t} := by
      rw [← Ideal.span_singleton_pow]
      exact (pow_dvd_pow _ (Fin.is_le (g.2 i))).trans (pow_dvd_pow_of_dvd (hmM g) _)
    have hDivEq2 : Ideal.span {upperUnit g ^ (g.2 i : ℕ)} ∣
        Ideal.span {(M : 𝓞 F) ^ rankBound2 N t * ∑ j, B g.1 i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm g, mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (placeClassIdeal N q t hN1 T fF a g ^ _)]
      exact mul_dvd_mul hMPowDvdSpan hU5
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp hDivEq2
  choose scaledEntry hRelation16 using hrel
  have hW : ∀ v : FinitePlace F, ∃ g, v (((M ^ maxExponent2 N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ g' ∈ Finset.univ.erase g, upperUnit g' ^ controlExponent N q t g' : 𝓞 F) : F) := by
    intro v
    refine ⟨placeMultiIndex N q t hN1 fF a v, ?_⟩
    have hnot : ¬ (∏ g' ∈ Finset.univ.erase (placeMultiIndex N q t hN1 fF a v),
        placeClassIdeal N q t hN1 T fF a g' ^ controlExponent N q t g') ≤
        v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g', hg', hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have hWitness := mem_of_prod_pow_le_maximalIdeal v (T.filter (fun v' => placeMultiIndex N q t hN1 fF a v' =
          g')) (fun v' => exponentDivisor (baseScale3 N t) (a v'))
        (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp hg').1 (Finset.mem_filter.mp hWitness).2.symm
    obtain ⟨z, hZMem, hZNotMem⟩ := SetLike.not_le_iff_exists.mp hnot
    apply place_le_of_mul_mem_span v z _ _ hZNotMem
    have e1 : ∀ g', Ideal.span {upperUnit g' ^ controlExponent N q t g'} =
        placeClassIdeal N q t hN1 T fF a g' ^ controlExponent N q t g' * m g' ^ controlExponent N q t g' := by
      intro g'
      rw [← Ideal.span_singleton_pow, hm g', mul_pow]
    have hDivEq2 : Ideal.span {∏ g' ∈ Finset.univ.erase (placeMultiIndex N q t hN1 fF a v), upperUnit g' ^ controlExponent N q t g'} ∣
        (∏ g' ∈ Finset.univ.erase (placeMultiIndex N q t hN1 fF a v), placeClassIdeal N q t hN1 T fF a g' ^ controlExponent N q t g') *
          Ideal.span {((M ^ maxExponent2 N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g' ∈ Finset.univ.erase (placeMultiIndex N q t hN1 fF a v), m g' ^ controlExponent N q t g'
          ∣ ∏ g' ∈ Finset.univ.erase (placeMultiIndex N q t hN1 fF a v), Ideal.span {((Ideal.absNorm (m g') :
              ℤ) : 𝓞 F)} ^ maxExponent2 N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g' _ =>
              (pow_dvd_pow_of_dvd (hMDvdSpan g') _).trans (pow_dvd_pow _ (multiIndexWeight_le_bound N q t g'))
        _ ∣ ∏ g', Ideal.span {((Ideal.absNorm (m g') : ℤ) : 𝓞 F)} ^ maxExponent2 N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
        _ = Ideal.span {((M ^ maxExponent2 N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, hMDef]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp hDivEq2 (Ideal.mul_mem_mul hZMem (Ideal.mem_span_singleton_self _))
  obtain ⟨A, hASpec, hABound⟩ := hExistsMultiplier d F hd (ControlIndex N q (rankBound2 N t)) (fun g =>
      upperUnit g ^ controlExponent N q t g)
    (M ^ maxExponent2 N q t) (fun g => pow_ne_zero _ (huNeZero g)) (pow_ne_zero _ hMPos.ne') hW

  have hHeightNonneg : ∀ g, 0 ≤ HeightElimination.logHouse (upperUnit g) := fun g => logHouse_nonneg3 (upperUnit g)
  have hwb := auxiliary_kappa_bounds N q d t hN hq hdPos
  have hHeightBound11 : integerLogHeight M ≤ (kappa26_2 N q d t u : ℝ) * matrixDiscriminantHeight B := by
    have h := hKappaBound (controlCount N q t * d) 0 (hNatBounds _ 0 (by omega) (by omega))
    push_cast at h
    rw [hLogHeight]
    linarith
  have hHeightLeJ : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := hHeightBound g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left (mul_nonneg (by positivity) hJNonneg) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) hJNonneg
    linarith
  have hAUpperBound : ∀ g, HeightElimination.logHouse (A g) ≤ heightCap N q d t * J := by
    intro g
    have h1 := hABound g
    have hV : ∑ g', HeightElimination.logHouse (upperUnit g' ^ controlExponent N q t g') ≤ maxExponent2 N q t *
        (controlCount N q t * discriminantHeightBound F d + 6 * N * J) := by
      calc ∑ g', HeightElimination.logHouse (upperUnit g' ^ controlExponent N q t g') ≤ ∑ g', (maxExponent2 N q t :
          ℝ) * HeightElimination.logHouse (upperUnit g') :=
            Finset.sum_le_sum fun g' _ => (logHouse_pow_le3 _ _).trans
              (mul_le_mul_of_nonneg_right (by exact_mod_cast multiIndexWeight_le_bound N q t g') (hHeightNonneg g'))
        _ = maxExponent2 N q t * ∑ g', HeightElimination.logHouse (upperUnit g') := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hSumUpperUnitBound (Nat.cast_nonneg _)
    have hx : integerLogHeight (M ^ maxExponent2 N q t) ≤ maxExponent2 N q t * (controlCount N q t * d *
        discriminantHeightBound F d) := by
      have hOneLeMPow : (1 : ℝ) ≤ ((M ^ maxExponent2 N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold integerLogHeight
      rw [abs_of_pos (by linarith), max_eq_right hOneLeMPow]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hLogMBound (Nat.cast_nonneg _)
    simp only [card_matrixMultiIndex] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := hKappaBound ((d + 2) * maxExponent2 N q t * controlCount N q t + maxExponent2 N q t *
        controlCount N q t * d + controlCount N q t + 1) 0
      (hNatBounds _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * maxExponent2 N q t + 1 : ℕ) : ℝ) * J ≤ heightCap N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) hJNonneg
    push_cast at h5
    linarith
  have hTermBound : ∀ g i b, HeightElimination.logHouse (scaledEntry g i b) ≤ heightCap N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (hSeqBound b' j))
    have hHouseBBound : ∀ j, house ((B g.1 i j : 𝓞 F) : F) ≤ matrixFamilyHouse B := fun j => by
      unfold matrixFamilyHouse
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g.1 ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g.1 i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g.1 i j' : 𝓞 F) : F)).bddAbove j
    have hHouseSumBound : house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) ≤
        N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g.1 i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (hHouseBBound j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit g))) with hc0
    have hCZeroPos : 0 < c0 := Real.exp_pos _
    have hCZeroLeOne : c0 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hHeightNonneg g])
    have hIndexBound := (norm_and_place_logHouse_bounds d F hd (upperUnit g)).2 (huNeZero g)
    set Q := (M : ℝ) ^ rankBound2 N t * (N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (rankBound2 N t * (((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit g))) with hE
    have hCPowMulEEqOne : c0 ^ rankBound2 N t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have hOneLeQ : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := one_le_mul_of_one_le_of_one_le hOneLeMax e1
      have e3 : (1 : ℝ) ≤ N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) e3
    have hEBound : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (hHeightNonneg g)))
    have hEmbedNormLe : ∀ φ : F →+* ℂ, ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((upperUnit g : 𝓞 F) : F)‖ := by
        have h := hIndexBound (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((upperUnit g : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr ((RingOfIntegers.coe_ne_zero_iff).mpr (huNeZero g)))
        calc c0 ≤ Real.exp (Real.log ‖φ ((upperUnit g : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have hMPowMulSumEq : ((M : ℤ) : F) ^ rankBound2 N t * ((∑ j, B g.1 i j * y b j : 𝓞 F) : F) =
          ((upperUnit g : 𝓞 F) : F) ^ (g.2 i : ℕ) * ((scaledEntry g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (hRelation16 g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) hMPowMulSumEq
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ rankBound2 N t ≤ ‖φ ((upperUnit g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
        (pow_le_pow_of_le_one hCZeroPos.le hCZeroLeOne (Fin.is_le (g.2 i))).trans (pow_le_pow_left₀ hCZeroPos.le hw _)
      have hAbsM : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [hAbsM] at hn
      have hNormNonneg := norm_nonneg (φ ((scaledEntry g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ * c0 ^ rankBound2 N t ≤ Q := by
        rw [hQ]
        calc ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ * c0 ^ rankBound2 N t ≤
              ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ * ‖φ ((upperUnit g : 𝓞 F) : F)‖ ^ (g.2 i : ℕ) :=
              mul_le_mul_of_nonneg_left hce hNormNonneg
          _ = (M : ℝ) ^ rankBound2 N t * ‖φ (((∑ j, B g.1 i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hHouseSumBound) (pow_nonneg (by linarith) _)
      calc ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ = ‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ * (c0 ^ rankBound2 N t *
          E) := by rw [hCPowMulEEqOne, mul_one]
        _ = (‖φ ((scaledEntry g i b : 𝓞 F) : F)‖ * c0 ^ rankBound2 N t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have hHeightApply := logHouse_le_log_of_norm_le (scaledEntry g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le hOneLeQ hEBound) hEmbedNormLe
    have hLogQMulE : Real.log (Q * E) = rankBound2 N t * Real.log M + (Real.log N + (Real.log (matrixFamilyHouse B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + rankBound2 N t * (((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit g)) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ rankBound2 N t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := mul_pos (by linarith) (Real.exp_pos _)
      have hPosProd : (0 : ℝ) < N * (matrixFamilyHouse B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr hPosProd).ne' (Real.exp_pos _).ne', Real.log_mul hMr.ne' hPosProd.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne', Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [hLogQMulE] at hHeightApply
    have hScaledLogMBound : (rankBound2 N t : ℝ) * Real.log M ≤ rankBound2 N t * (controlCount N q t * d * discriminantHeightBound F d) :=
      mul_le_mul_of_nonneg_left hLogMBound (Nat.cast_nonneg _)
    have hLogNLe : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hLogMaxLe : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B := by rw [hH]; linarith
    have hInvLeOne : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hMulLe := mul_le_mul_of_nonneg_right hInvLeOne hJNonneg
    have hFactorLe : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have hScaledUpperUnitBound : ((d : ℝ) - 1) * HeightElimination.logHouse (upperUnit g) ≤ d *
        (discriminantHeightBound F d + 6 * N * J) :=
      mul_le_mul (by linarith) (hHeightBound g) (hHeightNonneg g) (by positivity)
    have hKappaMulBound := mul_le_mul_of_nonneg_left hScaledUpperUnitBound (Nat.cast_nonneg (rankBound2 N t))
    have hNLeMul : (N : ℝ) ≤ N * matrixDiscriminantHeight B := le_mul_of_one_le_right (by positivity) hOneLeH
    have h4 := hKappaBound (rankBound2 N t * controlCount N q t * d + rankBound2 N t * d) (N + 1) (hNatBounds _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * rankBound2 N t * d : ℕ) : ℝ) * J ≤ heightCap N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) hJNonneg
    push_cast at h5
    linarith

  have hMainBound : (exponentScale N q t : ℝ) * finiteExponentExcessSum T a - exponentScale N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * logOffset2 N q * J ≤ ∑ g, (controlExponent N q t g : ℝ) * Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
    have hΔ : 24 * (N : ℝ) * (N + 1) ≤ 1 / ((t : ℝ) + 1) * (baseScale3 N t : ℝ) := by
      have e : 1 / ((t : ℝ) + 1) * (baseScale3 N t : ℝ) = 24 * N * (N + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        unfold baseScale3
        push_cast
        ring
      rw [e]
    have hOrderBound4 : ∑ P : T, ((∑ i, a P.1 i : ℕ) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) ≤
        6 * (d : ℝ) * N * J := by
      exact (Finset.sum_coe_sort T (fun v => ((∑ i, a v i : ℕ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))).trans_le hValEq
    have h1 := hTS N d (baseScale3 N t) (exponentScale N q t) (logOffset2 N q) (1 / ((t : ℝ) + 1)) J (↥T) (fun P => a P.1)
      (fun P => Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal)) hTwoLeKappa (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by positivity) hJNonneg (fun P => hlg P.1) hΔ hOrderBound4
    have c1 : ∑ P : ↥T, (((∑ i, a P.1 i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    have c2 : ∑ P : ↥T, max 0 ((exponentScale N q t : ℝ) * (((∑ i, reducedExponent (baseScale3 N t) (a P.1) i :
        ℕ) : ℝ) - 1) - logOffset2 N q) *
          (exponentDivisor (baseScale3 N t) (a P.1) : ℝ) * Real.log (Ideal.absNorm P.1.maximalIdeal.asIdeal) =
        ∑ v ∈ T, max 0 ((exponentScale N q t : ℝ) * (((∑ i, reducedExponent (baseScale3 N t) (a v) i : ℕ) : ℝ) - 1) - logOffset2 N q) *
          (exponentDivisor (baseScale3 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Finset.sum_coe_sort T (fun v => max 0 ((exponentScale N q t : ℝ) * (((∑ i, reducedExponent (baseScale3 N t) (a v) i : ℕ) : ℝ) - 1) -
        logOffset2 N q) * (exponentDivisor (baseScale3 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
    rw [c1, c2] at h1
    have hex : finiteExponentExcessSum T a = ∑ v ∈ T, (((∑ i, a v i : ℕ) : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      unfold finiteExponentExcessSum
      refine Finset.sum_congr rfl fun v hWitness => ?_
      have h2 := hValAux v hWitness
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hExponentEqMax : ∀ v, (controlExponent N q t (placeMultiIndex N q t hN1 fF a v) : ℝ) = max 0 ((exponentScale N q t : ℝ) *
        (((∑ i, reducedExponent (baseScale3 N t) (a v) i : ℕ) : ℝ) - 1) - logOffset2 N q) := fun v =>
      natCast_sub_eq_max (exponentScale N q t) (∑ i, reducedExponent (baseScale3 N t) (a v) i) (logOffset2 N q)
    have hSumAux3 : ∑ g, (controlExponent N q t g : ℝ) * Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) = ∑ v ∈ T,
        max 0 ((exponentScale N q t : ℝ) * (((∑ i, reducedExponent (baseScale3 N t) (a v) i : ℕ) : ℝ) - 1) - logOffset2 N q) *
          (exponentDivisor (baseScale3 N t) (a v) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
      calc ∑ g, (controlExponent N q t g : ℝ) * Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) =
          ∑ g, ∑ v ∈ T.filter (fun v => placeMultiIndex N q t hN1 fF a v = g),
            (controlExponent N q t (placeMultiIndex N q t hN1 fF a v) : ℝ) * (exponentDivisor (baseScale3 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hLog2 g, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v hWitness => ?_
            rw [(Finset.mem_filter.mp hWitness).2]
            ring
        _ = ∑ v ∈ T, (controlExponent N q t (placeMultiIndex N q t hN1 fF a v) : ℝ) * (exponentDivisor (baseScale3 N t) (a v) : ℝ) *
              Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := Finset.sum_fiberwise T (placeMultiIndex N q t hN1 fF a) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [hExponentEqMax v]
    have hU7 : ∑ g, (controlExponent N q t g : ℝ) * Real.log (Ideal.absNorm (placeClassIdeal N q t hN1 T fF a g)) ≤
        ∑ g, (controlExponent N q t g : ℝ) * Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hnorm]
      exact Real.log_le_log (hAbsNormPos g) (le_mul_of_one_le_right (hAbsNormPos g).le (hOneLeNormM g))
    have e3 : (exponentScale N q t : ℝ) * d * (1 / ((t : ℝ) + 1)) * J / 4 = exponentScale N q t * d * J / (4 * ((t : ℝ) + 1)) := by
      field_simp
    rw [hex]
    linarith
  refine ⟨upperUnit, fun x => scaledEntry x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { hMNeZero := hMPos.ne'
      heightLe := hHeightBound11
      huNonzero := huNeZero
      relation2 := fun g i b => hRelation16 g i b
      sumIdentity := by
        have h := hASpec
        push_cast at h
        exact h
      uHeightLe := hHeightLeJ
      yHeightLe := fun x => hTermBound x.1 x.2.1 x.2.2
      aHeightLe := hAUpperBound
      auxiliary_structure_of_components := hMainBound }

end ArithmeticCore.Roth2.Subspace2
