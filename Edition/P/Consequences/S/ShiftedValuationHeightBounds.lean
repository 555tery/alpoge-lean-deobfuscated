/- Reading edition
Bounds sums of prime-log weights at finite places where x has a pole or x−i has a zero by
logarithmic heights, then assembles these into an implication between undefined height
statements.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset Real NumberField IsDedekindDomain Module StatementData Height

variable {K : Type} [Field K] [NumberField K]

private def zeroLog (y : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if v.valuation K y < 1 then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private def poleLog (x : K) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  if 1 < v.valuation K x then log (Ideal.absNorm v.asIdeal : ℝ) else 0

private lemma log_absNorm_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma zeroLog_nonneg (y : K) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ zeroLog y v := by
  unfold zeroLog
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma poleLog_nonneg (x : K) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ poleLog x v := by
  unfold poleLog
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma to_nnreal_exp_eq_zpow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma mul_log_absNorm_le_posLog (v : HeightOneSpectrum (𝓞 K)) (y : K) (k : ℕ)
    (h : WithZero.exp (k : ℤ) ≤ v.valuation K y) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y) := by
  have hN := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone h
  rw [to_nnreal_exp_eq_zpow, zpow_natCast] at hmono
  have hVal2 : (Ideal.absNorm v.asIdeal : ℝ) ^ k ≤ FinitePlace.mk v y := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    exact_mod_cast hmono
  have hN1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ k := pow_pos (zero_lt_one.trans hN1) k
  calc (k : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ)
      = log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := (Real.log_pow _ k).symm
    _ ≤ log (FinitePlace.mk v y) := Real.log_le_log hpos hVal2
    _ ≤ Real.posLog (FinitePlace.mk v y) := le_max_right _ _

private lemma mul_log_absNorm_le_posLog_inv (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (k : ℕ) (h : v.valuation K y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  apply mul_log_absNorm_le_posLog
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp] at h
  rw [map_inv₀, ← WithZero.exp_log h0, ← WithZero.exp_neg, WithZero.exp_le_exp]
  omega

private lemma log_absNorm_le_posLog_inv2 (v : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : v.valuation K y < 1) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have key := mul_log_absNorm_le_posLog_inv v hy 1 (by
    rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma log_absNorm_le_posLog (v : HeightOneSpectrum (𝓞 K)) {x : K}
    (h : 1 < v.valuation K x) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x) := by
  have h0 : v.valuation K x ≠ 0 := ne_of_gt (zero_lt_one.trans h)
  have key := mul_log_absNorm_le_posLog v x 1 (by
    rw [← WithZero.exp_log h0, WithZero.one_lt_exp_iff] at h
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
    omega)
  simpa using key

private lemma support_posLog_finite (y : K) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) ↦
      Real.posLog (FinitePlace.mk v y)).Finite := by
  by_cases hy : y = 0
  · convert Set.finite_empty
    ext v
    simp [hy]
  have h : (Function.mulSupport fun w : FinitePlace K ↦ w y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hinj : Function.Injective fun v : HeightOneSpectrum (𝓞 K) ↦ FinitePlace.mk v :=
    FinitePlace.equivHeightOneSpectrum.symm.injective
  refine (h.preimage fun a _ b _ hab ↦ hinj hab).subset fun v hWitness ↦ ?_
  simp only [Function.mem_support, Set.mem_preimage, Function.mem_mulSupport] at hWitness ⊢
  intro h1
  exact hWitness (by rw [h1, Real.posLog_one])

private lemma finsum_posLog_le_logHeight (y : K) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) ≤ logHeight₁ y := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y) =
      ∑ᶠ w : FinitePlace K, Real.posLog (w y) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ Real.posLog (w y))
  have h2 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v y) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  rw [h1]
  linarith

private lemma numerator_prime_log_le_pos_log_inv {y : K} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    zeroLog y v ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  unfold zeroLog
  split_ifs with h
  · exact log_absNorm_le_posLog_inv2 v hy h
  · exact Real.posLog_nonneg

private lemma denominator_prime_log_le_pos_log (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    poleLog x v ≤ Real.posLog (FinitePlace.mk v x) := by
  unfold poleLog
  split_ifs with h
  · exact log_absNorm_le_posLog v h
  · exact Real.posLog_nonneg

omit [NumberField K] in
private lemma support_subset_of_le {f g : HeightOneSpectrum (𝓞 K) → ℝ} (hf : ∀ v, 0 ≤ f v)
    (h : ∀ v, f v ≤ g v) : Function.support f ⊆ Function.support g := fun v hWitness ↦
  ((lt_of_le_of_ne (hf v) (Ne.symm hWitness)).trans_le (h v)).ne'

private lemma support_zeroLog_finite {y : K} (hy : y ≠ 0) :
    (Function.support (zeroLog y)).Finite :=
  (support_posLog_finite y⁻¹).subset
    (support_subset_of_le (zeroLog_nonneg y) (numerator_prime_log_le_pos_log_inv hy))

private lemma support_poleLog_finite (x : K) : (Function.support (poleLog x)).Finite :=
  (support_posLog_finite x).subset (support_subset_of_le (poleLog_nonneg x) (denominator_prime_log_le_pos_log x))

private lemma finsum_zeroLog_le {y : K} (hy : y ≠ 0) :
    ∑ᶠ v, zeroLog y v ≤ logHeight₁ y := by
  calc ∑ᶠ v, zeroLog y v ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 K), Real.posLog (FinitePlace.mk v y⁻¹) :=
        finsum_le_finsum (support_zeroLog_finite hy) (support_posLog_finite y⁻¹)
          (numerator_prime_log_le_pos_log_inv hy)
    _ ≤ logHeight₁ y⁻¹ := finsum_posLog_le_logHeight y⁻¹
    _ = logHeight₁ y := logHeight₁_inv y

private lemma finsum_poleLog_le (x : K) : ∑ᶠ v, poleLog x v ≤ logHeight₁ x :=
  (finsum_le_finsum (support_poleLog_finite x) (support_posLog_finite x)
    (denominator_prime_log_le_pos_log x)).trans (finsum_posLog_le_logHeight x)

private lemma finsum_add_log_absNorm_le {y : K} (hy : y ≠ 0) (w : HeightOneSpectrum (𝓞 K))
    (hw : w.valuation K y ≤ WithZero.exp (-2)) :
    ∑ᶠ v, zeroLog y v + log (Ideal.absNorm w.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  set g : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹) with hg
  set S := (support_posLog_finite y⁻¹).toFinset
  have hlt : w.valuation K y < 1 :=
    hw.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num))
  have hWeightAux4 : 2 * log (Ideal.absNorm w.asIdeal : ℝ) ≤ g w := by
    have := mul_log_absNorm_le_posLog_inv w hy 2 (by simpa using hw)
    rw [Nat.cast_ofNat] at this
    exact this
  have hwAux4 : w ∈ S := by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact ((mul_pos two_pos (log_absNorm_pos w)).trans_le hWeightAux4).ne'
  have hzLeS : Function.support (zeroLog y) ⊆ S := by
    rw [Set.Finite.coe_toFinset]
    exact support_subset_of_le (zeroLog_nonneg y) (numerator_prime_log_le_pos_log_inv hy)
  have hFix : Function.support g ⊆ S := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_finsetSum_of_support_subset _ hzLeS, ← Finset.add_sum_erase S _ hwAux4]
  have hsum : ∑ v ∈ S, g v ≤ logHeight₁ y := by
    rw [← finsum_eq_finsetSum_of_support_subset _ hFix, ← logHeight₁_inv y]
    exact finsum_posLog_le_logHeight y⁻¹
  rw [← Finset.add_sum_erase S _ hwAux4] at hsum
  have hRest : ∑ v ∈ S.erase w, zeroLog y v ≤ ∑ v ∈ S.erase w, g v :=
    Finset.sum_le_sum fun v _ ↦ numerator_prime_log_le_pos_log_inv hy v
  have hzw : zeroLog y w = log (Ideal.absNorm w.asIdeal : ℝ) := by
    simp only [zeroLog, hlt, ↓reduceIte]
  linarith

private lemma le_absNorm_of_mem {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K))
    (h : (p : 𝓞 K) ∈ w.asIdeal) : p ≤ Ideal.absNorm w.asIdeal := by
  have hdvd : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℤ (𝓞 K) := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast] at h1
    simpa using h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hk
    exact w.isPrime.ne_top hk
  rw [hk]
  exact Nat.le_self_pow hKNeZero p

private lemma logHeight_natCast_le2 (n : ℕ) :
    logHeight₁ (n : K) ≤ n * (finrank ℚ K * log 2) := by
  have slotDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  induction n with
  | zero => simp
  | succ n ih =>
    have h := logHeight₁_add_le (n : K) 1
    rw [logHeight₁_one, slotDegree] at h
    push_cast
    linarith

private lemma logHeight_sub_natCast_le (x : K) (i : ℕ) :
    logHeight₁ (x - i) ≤ logHeight₁ x + (i + 1) * (finrank ℚ K * log 2) := by
  have slotDegree : ((totalWeight K : ℕ) : ℝ) = finrank ℚ K := by exact_mod_cast totalWeight_eq_finrank K
  have h := logHeight₁_add_le x (-(i : K))
  rw [logHeight₁_neg, slotDegree, ← sub_eq_add_neg] at h
  have hi := logHeight_natCast_le2 (K := K) i
  linarith

private lemma poleOrZero_log_le (x : K) (J : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (if 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1 then
        log (Ideal.absNorm v.asIdeal : ℝ) else 0) ≤
      poleLog x v + ∑ i ∈ range J, zeroLog (x - i) v := by
  have hsum : 0 ≤ ∑ i ∈ range J, zeroLog (x - i) v :=
    Finset.sum_nonneg fun i _ ↦ zeroLog_nonneg _ v
  split_ifs with h
  · rcases h with h | h
    · have : poleLog x v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [poleLog, h, ↓reduceIte]
      linarith
    · rw [map_prod] at h
      obtain ⟨i, hi, hlt⟩ : ∃ i ∈ range J, v.valuation K (x - i) < 1 := by
        by_contra! hControl4
        exact (Finset.one_le_prod hControl4).not_gt h
      have h1 : zeroLog (x - i) v = log (Ideal.absNorm v.asIdeal : ℝ) := by
        simp only [zeroLog, hlt, ↓reduceIte]
      have h2 := Finset.single_le_sum (f := fun j : ℕ ↦ zeroLog (x - (j : K)) v)
        (fun j _ ↦ zeroLog_nonneg (x - (j : K)) v) hi
      have h3 := poleLog_nonneg x v
      linarith
  · linarith [poleLog_nonneg x v]

private lemma finsum_log_absNorm_le (x : K) (J : ℕ) (hx : ∀ i < J, x ≠ (i : K)) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 K))
        (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      ∑ᶠ v, poleLog x v + ∑ i ∈ range J, ∑ᶠ v, zeroLog (x - i) v := by
  have hNonzero : ∀ i ∈ range J, x - (i : K) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hz : ∀ i ∈ range J, (Function.support fun v ↦ zeroLog (x - i) v).Finite :=
    fun i hi ↦ support_zeroLog_finite (hNonzero i hi)
  have hSupportFinite9 : (Function.support fun v ↦ ∑ i ∈ range J, zeroLog (x - i) v).Finite := by
    refine ((range J).finite_toSet.biUnion fun i hi ↦ hz i hi).subset fun v hWitness ↦ ?_
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    exact hWitness (Finset.sum_eq_zero fun i hi ↦ hnot i hi)
  have hG : (Function.support fun v ↦
      poleLog x v + ∑ i ∈ range J, zeroLog (x - i) v).Finite :=
    ((support_poleLog_finite x).union hSupportFinite9).subset (Function.support_add _ _)
  rw [← finsum_sum_comm (range J) (fun v i ↦ zeroLog (x - i) v) hz,
    ← finsum_add_distrib (support_poleLog_finite x) hSupportFinite9]
  simp_rw [finsum_eq_if]
  refine finsum_le_finsum (hG.subset (support_subset_of_le (fun v ↦ ?_) (poleOrZero_log_le x J)))
    hG (poleOrZero_log_le x J)
  split_ifs
  exacts [(log_absNorm_pos v).le, le_rfl]

private lemma finsum_zeroLog_add_le {x : K} {i J : ℕ} (hi : i < J)
    (hx : ∀ i < J, x ≠ (i : K)) {I : Finset ℕ} {P : ℝ} (hP : 0 < P)
    (hw : ∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
      (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) :
    ∑ᶠ v, zeroLog (x - i) v + (if i ∈ I then log P else 0) ≤ logHeight₁ (x - i) := by
  have hNonzero : x - (i : K) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  split_ifs with hI
  · obtain ⟨p, w, hp, hPp, hAux3, hVal2⟩ := hw i hI
    have h1 := finsum_add_log_absNorm_le hNonzero w hVal2
    have h2 : log P ≤ log (Ideal.absNorm w.asIdeal : ℝ) :=
      Real.log_le_log hP (hPp.trans (by exact_mod_cast le_absNorm_of_mem hp w hAux3))
    linarith
  · simpa using finsum_zeroLog_le hNonzero

theorem shifted_product_places_bound : SharpHeightImpliesSquareBound := by
  intro hCardIter s J
  set Q : ℚ[X] := ∏ i ∈ range J, (X - C (i : ℚ)) with hQ
  have hsep : Q.Separable :=
    separable_prod_X_sub_C_iff'.mpr fun a _ b _ hab ↦ by exact_mod_cast hab
  have hdeg : Q.natDegree = J := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, card_range]
  obtain ⟨C₀, hC₀⟩ := hCardIter Q hsep s 1 one_pos
  refine ⟨C₀ + J * J * log 2, ?_⟩
  intro K _ _ hs x I P hJP hIJ hx hw
  have hP : 0 < P := (Nat.cast_nonneg J).trans_lt hJP
  have hd : (0 : ℝ) < s := by rw [← hs]; exact_mod_cast Module.finrank_pos
  have hQx : aeval x Q = ∏ i ∈ range J, (x - i) := by
    simp [hQ, map_prod]
  have hEvalNe17 : aeval x Q ≠ 0 := by
    rw [hQx]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr (hx i (Finset.mem_range.mp hi))
  have hSAux := hC₀ K hs x hEvalNe17
  simp only [hdeg] at hSAux
  have hTruncEq := finsum_log_absNorm_le x J hx
  have hUpperEstimate := finsum_poleLog_le x
  have hPointSet : ∑ i ∈ range J, (∑ᶠ v, zeroLog (x - i) v + (if i ∈ I then log P else 0)) ≤
      ∑ i ∈ range J, logHeight₁ (x - i) :=
    Finset.sum_le_sum fun i hi ↦
      finsum_zeroLog_add_le (Finset.mem_range.mp hi) hx hP hw
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hIJ,
    Finset.sum_const, nsmul_eq_mul] at hPointSet
  have hHeightSumBound : ∑ i ∈ range J, logHeight₁ (x - i) ≤
      ∑ i ∈ range J, (logHeight₁ x + J * (s * log 2)) := by
    refine Finset.sum_le_sum fun i hi ↦ (logHeight_sub_natCast_le x i).trans ?_
    have hiNotMem : (i : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.mp hi
    rw [hs]
    have : 0 ≤ (s : ℝ) * log 2 := mul_nonneg hd.le (Real.log_nonneg one_le_two)
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hHeightSumBound
  unfold truncCount2 at hSAux
  unfold ht at hSAux ⊢
  rw [hQx, hs] at hSAux
  rw [hs]
  set T := ∑ᶠ (v : HeightOneSpectrum (𝓞 K))
    (_ : 1 < v.valuation K x ∨ v.valuation K (∏ i ∈ range J, (x - i)) < 1),
    log (Ideal.absNorm v.asIdeal : ℝ)
  set H := logHeight₁ x
  set L := log |(discr K : ℝ)|
  have hJLogNonneg : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with hIndexJ | hIndexJ
    · simp [hIndexJ]
    · exact mul_nonneg (Nat.cast_nonneg J) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ J := by exact_mod_cast hIndexJ
        linarith))
  have e1 : ((J : ℝ) - 1 - 1) * H ≤ T + L + C₀ * s := by
    have h := mul_le_mul_of_nonneg_right hSAux hd.le
    have hFirstProduct : ((J : ℝ) - 1 - 1) * (H / s) * s = ((J : ℝ) - 1 - 1) * H := by field_simp
    have hSecondProduct : (T / s + (L / s + C₀)) * s = T + L + C₀ * s := by field_simp; ring
    linarith
  rw [div_le_iff₀ hd]
  have hDeltaLe4 : (3 * (H / s) + J * log (2 * J) + L / s + (C₀ + J * J * log 2)) * s =
      3 * H + J * log (2 * J) * s + L + C₀ * s + J * J * log 2 * s := by
    field_simp
    ring
  have hJs : 0 ≤ (J : ℝ) * log (2 * J) * s := mul_nonneg hJLogNonneg hd.le
  rw [hDeltaLe4]
  nlinarith

end ArithmeticResults
