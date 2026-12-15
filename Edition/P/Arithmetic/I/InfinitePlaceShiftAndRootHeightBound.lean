/- Reading edition
Bounds the number of integer shifts landing close to zero at infinite places and uses
resultant house estimates to bound the height of discriminant roots and establish a
parameterized height constant.
-/

import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions

noncomputable section
namespace ArithmeticCore.D.ReductionOrSmallHeightStatement
open NumberField Polynomial ArithmeticCore.D.WittFiltrationCriterion ArithmeticCore.D.TranscendenceBasisAlgSize

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem card_infinitePlace_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem card_small_shifts_le_one (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have hJ1Lt : j₁ < j₂ + 1 := by exact_mod_cast a1
  have hJ2Lt : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem exists_shift_weighted_dist_le (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_small_shifts_le_one w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact card_infinitePlace_le_finrank
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, hjMem, hjNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at hjNotMem
  refine ⟨j, by rw [hS, Finset.mem_range] at hjMem; omega, fun h0 => hjNotMem.2 (Finset.mem_filter.2 ⟨hjMem, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact hjNotMem.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjMem, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem HomogeneousMonicForm.form_of_integral_form {a N : ℕ} {ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N ParameterInputIndex) :
    WeightedMonicForm a N (chartTransform ParameterInputIndex) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem height_bound_of_presentation2 {cr : ℕ → ℕ → ℕ → ℕ} (hs : NormCoeffBoundStatement cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : HomogeneousMonicForm a N ParameterInputIndex) {L : ℝ} (hL : 0 ≤ L)
    (hLogHouse3 : ∀ i e, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative ParameterInputIndex).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : StatementData.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapResultant : MvPolynomial.map (algebraMap (𝓞 F) F) (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) =
      normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)) := by
    rw [derivative_map]
    exact map_adjoin_root_norm_mk (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative ParameterInputIndex)
  have hFormSpec := resultant_isHomogeneous (HomogeneousMonicForm.form_of_integral_form hG)
  have hh : (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)).IsHomogeneous (N * (a * (N - 1))) :=
    is_homogeneous_of_map_injective3 hinj (by rw [hMapResultant]; exact hFormSpec)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)) with hPDef6
  have hAevalZero : Polynomial.aeval t P = 0 := by rw [hPDef6, aeval_homogeneous_eval, hMapResultant]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply hPairZeroOne
    rw [dehomogenize_pow_eq hFormSpec, ← hMapResultant, MvPolynomial.coeff_map, ← coeff_aeval_one_X_of_homogeneous hh, ← hPDef6,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hAevalZero)
  rw [Algebra.smul_def] at hy
  have h1 := ht_le_log_house_denominator_add_log_two hc0 hy hw
  have hlc : ArithmeticCore.HeightElimination.logHouse P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases homogeneous_coeff_cases hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have hHeightBound := hs a N d F hd ParameterInputIndex (derivative ParameterInputIndex) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (coeff_is_homogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) hLogHouse3 hDL e
      have hLeadCoeff : P.coeff P.natDegree = (resultantNorm ParameterInputIndex (derivative ParameterInputIndex)).coeff e := he
      unfold ArithmeticCore.HeightElimination.logHouse
      rw [leadingCoeff, hLeadCoeff]
      exact hHeightBound
  linarith

end Root

end ArithmeticCore.D.ReductionOrSmallHeightStatement

namespace ArithmeticCore.D
open NumberField Polynomial ArithmeticCore.D.WittFiltrationCriterion ArithmeticCore.D.TranscendenceBasisAlgSize ArithmeticCore.D.ReductionOrSmallHeightStatement

section admissibleDefect
variable {F : Type} [Field F] [NumberField F]
open Module

def degreeBoundFn (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def combinedDegreeBound (a N d : ℕ) : ℕ := (a * N + 2) * (degreeBoundFn a N d + d + 2)

def combinedBound2 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + combinedDegreeBound a N d) + 1 + degreeBoundFn a N d + combinedDegreeBound a N d

theorem coefficient_height_estimate {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ degreeBoundFn a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ combinedDegreeBound a N d * X := by
  have key : n + (1 + n + c) * d + n * degreeBoundFn a N d ≤ combinedDegreeBound a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (degreeBoundFn a N d) hn
    unfold combinedDegreeBound
    nlinarith
  have hDegBound : ((n + (1 + n + c) * d + n * degreeBoundFn a N d : ℕ) : ℝ) ≤ combinedDegreeBound a N d := by
    exact_mod_cast key
  push_cast at hDegBound
  have hj' : (j : ℝ) ≤ degreeBoundFn a N d := by exact_mod_cast hj
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hNNonneg hX
  have e2 : (n : ℝ) * j ≤ n * degreeBoundFn a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hNNonneg).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * degreeBoundFn a N d) * X := by nlinarith
    _ ≤ combinedDegreeBound a N d * X := mul_le_mul_of_nonneg_right hDegBound (by linarith)

theorem ht_zero6 : StatementData.ht (0 : F) = 0 := by
  simp [StatementData.ht]

theorem log_house_eq_zero_of_le_one {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem house_natCast (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem root_height_bound_of_resultant_bound {cr : ℕ → ℕ → ℕ → ℕ} (hs : NormCoeffBoundStatement cr) : IntegralModelReductionStatement (combinedBound2 cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set auxValue := curveComplexity G α β lam with hDef8
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have hHtNonneg : ∀ p : BinaryPolynomial F, 0 ≤ multivariateCoeffHeightSum p := fun p => Finset.sum_nonneg fun _ _ => height_nonneg4 _
  have hSumNonneg : 0 ≤ nestedCoeffHeightSum G := Finset.sum_nonneg fun _ _ => hHtNonneg _
  have hLogDiscNonneg : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := height_nonneg4 α
  have hBetaNonneg := height_nonneg4 β
  have hLamNonneg := hHtNonneg lam
  have hX1 : 1 ≤ auxValue := by simp only [hDef8, curveComplexity]; linarith
  have hAuxNonneg : 0 ≤ auxValue := by linarith
  have hsum : nestedCoeffHeightSum G + multivariateCoeffHeightSum lam + StatementData.ht α + StatementData.ht β ≤ auxValue := by simp only [hDef8, curveComplexity]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := degreeBoundFn a N d with hJDef2
  set K0 := combinedDegreeBound a N d with hK0Def
  have hRootConstEq : ((combinedBound2 cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [combinedBound2, hJDef2, hK0Def]
    push_cast
    ring
  have hCrNonneg2 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have hKZeroNonneg : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJNonneg : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hNNonneg2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hProductNonneg10 : (0 : ℝ) ≤ (combinedBound2 cr a N d : ℝ) * auxValue := by positivity
  have hCrMulNonneg : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg hCrNonneg2 (by positivity)
  have hK0MulLe : (K0 : ℝ) * auxValue ≤ (combinedBound2 cr a N d : ℝ) * auxValue := by
    refine mul_le_mul_of_nonneg_right ?_ hAuxNonneg
    rw [hRootConstEq]
    linarith only [hCrMulNonneg, hJNonneg]
  have hJMulLe : (J : ℝ) * auxValue ≤ (combinedBound2 cr a N d : ℝ) * auxValue := by
    refine mul_le_mul_of_nonneg_right ?_ hAuxNonneg
    rw [hRootConstEq]
    linarith only [hCrMulNonneg, hKZeroNonneg]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : BinaryPolynomial F).coeff e = 0 := fun e => by simp
  have hZeroCoeff : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases hScalarCondition : t = 0
  · left
    rw [hScalarCondition, ht_zero6]
    exact hProductNonneg10
  have hFormAux := resultant_isHomogeneous hD.form
  have hDiscNeZero := resultant_derivative_ne_zero hD
  obtain ⟨j, hJLe, hJZero, hwj⟩ := exists_shift_weighted_dist_le t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (normInAdjoinRoot G (derivative G))) (dehomogenize_ne_zero2 hFormAux hDiscNeZero)
  have hJLeCap : j ≤ J := hJLe.trans (by
    rw [hd, hJDef2, degreeBoundFn]
    exact Nat.add_le_add_left (natDegree_dehomogenize_le2 hFormAux) _)
  have hCompanionEvalNeZero : MvPolynomial.eval ![-(j : F), 1] (normInAdjoinRoot G (derivative G)) ≠ 0 := by
    rwa [eval_aeval_dehomogenize] at hJZero
  have hJCastLe : (j : ℝ) ≤ J := by exact_mod_cast hJLeCap
  have hJLogLe : (j : ℝ) * Real.log 2 ≤ J * auxValue :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul hJCastLe hLogTwoLeOne hLogTwoNonneg hJNonneg
      _ ≤ J * auxValue := mul_le_mul_of_nonneg_left hX1 hJNonneg
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwj (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have hDenomNeZero2 : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ hScalarCondition]; ring
    rw [e]
    exact mul_ne_zero hScalarCondition hu0
  have hDivEqInvShift : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff hScalarCondition, add_mul, inv_mul_cancel₀ hScalarCondition],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := hwj w
    rw [hDivEqInvShift, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have hHtShift := (ArithmeticCore.F.hA8 F (t⁻¹ + (j : F))).2.2.1
  have hHtT := (ArithmeticCore.F.hA8 F t).2.2.1
  have hDivHeightLe : StatementData.ht (t / (1 + (j : F) * t)) ≤ StatementData.ht t + j * Real.log 2 := by
    rw [hDivEqInvShift, hHtShift]
    have := ht_add_nat_cast_le t⁻¹ j
    rwa [hHtT] at this
  have hTHeightLe : StatementData.ht t ≤ StatementData.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [hDivEqInvShift, hHtShift]
    have := ht_sub_nat_cast_le (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, hHtT] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_common_denominator_log_le2 (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_common_denominator_log_le2 lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, hm3Pos, hm3Mul, hm3Bound⟩ := exists_common_denominator_log_le2 (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hm3Pos
  have hDenomNeZero : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with hRDef
  have hNatMem : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have hIntMulMem : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have hCoeffMem : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := hIntMulMem m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (hNatMem _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have hLamCoeffMem : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := hIntMulMem m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (hNatMem _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have hAlphaMem : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := hIntMulMem m₃ _ (hm3Mul 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (hNatMem _) h
  have hBetaMem : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := hIntMulMem m₃ _ (hm3Mul 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (hNatMem _) h
  have hLogDenomLe : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * auxValue := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * StatementData.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * nestedCoeffHeightSum G := by
      rw [Finset.sum_sigma, nestedCoeffHeightSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [multivariateCoeffHeightSum, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * StatementData.ht (lam.coeff e) = finrank ℚ F * multivariateCoeffHeightSum lam := by
      rw [multivariateCoeffHeightSum, Finset.mul_sum]
    have hHtSum : ∑ i : Fin 2, (finrank ℚ F : ℝ) * StatementData.ht (![α, β] i) =
        finrank ℚ F * (StatementData.ht α + StatementData.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [hHtSum, hdR] at hm3Bound
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum hdNonneg
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at hm3Bound
    linarith only [this, hl₁, hl₂, hm3Bound]
  have hHouseFromHt : ∀ x : F, StatementData.ht x ≤ auxValue → Real.log (max 1 (house x)) ≤ d * auxValue := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := exists_denominator_and_house_bound x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hdNonneg)
  have hCoeffHouse : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * auxValue := by
    intro i e
    refine hHouseFromHt _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc StatementData.ht ((G.coeff i).coeff e) ≤ multivariateCoeffHeightSum (G.coeff i) :=
            Finset.single_le_sum (f := fun e => StatementData.ht ((G.coeff i).coeff e)) (fun _ _ => height_nonneg4 _) he
          _ ≤ nestedCoeffHeightSum G := Finset.single_le_sum (f := fun i => multivariateCoeffHeightSum (G.coeff i)) (fun _ _ => hHtNonneg _) hi
          _ ≤ auxValue := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, ht_zero6]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, ht_zero6]
      linarith
  have hLamHouse : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * auxValue := by
    intro e
    refine hHouseFromHt _ ?_
    by_cases he : e ∈ lam.support
    · calc StatementData.ht (lam.coeff e) ≤ multivariateCoeffHeightSum lam :=
          Finset.single_le_sum (f := fun e => StatementData.ht (lam.coeff e)) (fun _ _ => height_nonneg4 _) he
        _ ≤ auxValue := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, ht_zero6]
      linarith
  have hAlphaHouse : Real.log (max 1 (house α)) ≤ d * auxValue := hHouseFromHt α (by linarith)
  have hBetaHouse : Real.log (max 1 (house β)) ≤ d * auxValue := hHouseFromHt β (by linarith)
  generalize m₁ * m₂ * m₃ = m at hCoeffMem hLamCoeffMem hAlphaMem hBetaMem hLogDenomLe hm1 hDenomNeZero
  have hmLeExp : (m : ℝ) ≤ Real.exp (d * auxValue) := (Real.log_le_iff_le_exp (by positivity)).1 hLogDenomLe
  have hMapCoeffMem : ∀ i, (G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := scaled_shear_scale_mem_integral_map_range (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [weight_one_fin_two] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hNatMem m) (e 0 + e 1 - 1)) (hCoeffMem i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨ParameterInputIndex, hGLift⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hMapCoeffMem i))
  have hGLiftEq : chartTransform ParameterInputIndex = G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F) := hGLift
  obtain ⟨lamInt, hLamIntEq⟩ := RingHom.mem_range.1 (scaled_shear_scale_mem_integral_map_range lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hNatMem m) (e 0 + e 1 + 1)) (hLamCoeffMem e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hAlphaMem (R.mul_mem (hNatMem j) hBetaMem))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hBetaMem
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hBetaOneCast : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have hLiftedInputs : WeightedCurveData a N (chartTransform ParameterInputIndex) (α₁ : F) (β₁ : F) (lamInt.map (algebraMap (𝓞 F) F)) := by
    rw [hGLiftEq, hLamIntEq, hα₁', hBetaOneCast]
    exact shear_preserves_curve_data hD hDenomNeZero (j : F)
  have hFormInt : HomogeneousMonicForm a N ParameterInputIndex := form_bound_map_of_injective RingOfIntegers.coe_injective (WeightedMonicForm.toRingForm hLiftedInputs.form)
  have hDerivativePairEq : normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex)) =
      shearScale (m : F) (j : F) (normInAdjoinRoot G (derivative G)) := by
    rw [hGLiftEq]
    exact resultant_map_linear_subst hD.form.monic _ _
  have hPairZeroOne : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) ≠ 0 := by
    rw [hDerivativePairEq, eval_shear, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_smul_of_homogeneous13 hFormAux]
    exact mul_ne_zero (pow_ne_zero _ hDenomNeZero) hCompanionEvalNeZero
  have hScaledPoint : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hEvalEq : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) := by
    rw [hDerivativePairEq, eval_shear, hScaledPoint, eval_smul_of_homogeneous13 hFormAux]
  have hEval2Eq : (chartTransform ParameterInputIndex).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hGLiftEq, linear_subst_eval hD.form (m : F) (j : F) s t hDenomNeZero2, hst, mul_zero]
  have hCoeffCast : ∀ i e, (((ParameterInputIndex.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (shearScale (m : F) (j : F) : BinaryPolynomial F →+* BinaryPolynomial F)).coeff i).coeff e := by
    intro i e
    rw [← hGLiftEq, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hCoeffHouseLe : ∀ i e, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * auxValue := by
    intro i e
    rw [hCoeffCast, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_house_coeff_scaled_shear_scale_le (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (hCoeffHouse i)
        hLogDenomLe e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (coefficient_height_estimate hn (by omega) hJLeCap hX1)
    · have hle : house (((shearScale (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero2]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one2]
          · rw [house_zero2]
            exact zero_le_one
      rw [log_house_eq_zero_of_le_one hle]
      positivity
  have hLamIntHouse : ∀ e, Real.log (max 1 (house ((lamInt.coeff e : 𝓞 F) : F))) ≤ K0 * auxValue := by
    intro e
    have hce : ((lamInt.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * shearScale (m : F) (j : F) lam).coeff e := by
      rw [← hLamIntEq, MvPolynomial.coeff_map]
    rw [hce]
    have h := log_house_coeff_scaled_shear_scale_le hD.lambdaHomogeneous m j 2 hm1 (by positivity) hLamHouse hLogDenomLe e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (coefficient_height_estimate (by omega) (by omega) hJLeCap hX1)
  have hHouseScaled : ∀ x : F, Real.log (max 1 (house x)) ≤ d * auxValue → house ((m : F) * x) ≤ Real.exp (2 * (d * auxValue)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * auxValue) * Real.exp (d * auxValue) := by
          rw [house_natCast]
          exact mul_le_mul hmLeExp (house_le_exp_of_log_max_le hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * auxValue)) := by rw [← Real.exp_add]; ring_nf
  have hShiftBound := coefficient_height_estimate (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hJLeCap hX1
  push_cast at hShiftBound
  have hAlpha1House : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * auxValue := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * auxValue)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * auxValue)) + j * Real.exp (2 * (d * auxValue)) := by
            rw [house_natCast]
            exact add_le_add (hHouseScaled α hAlphaHouse) (mul_le_mul_of_nonneg_left (hHouseScaled β hBetaHouse) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * auxValue)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * auxValue)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * auxValue)) := (Real.exp_add _ _).symm
    refine (log_max_one_house_le_of_house_le_exp (by positivity) h).trans ?_
    linarith only [hShiftBound]
  have hBeta1House : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * auxValue := by
    rw [hBetaOneCast]
    refine (log_max_one_house_le_of_house_le_exp (by positivity) (hHouseScaled β hBetaHouse)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [hShiftBound, this]
  have hMulLeAdd : (K0 : ℝ) * auxValue ≤ (N + K0) * auxValue := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hNNonneg2) hAuxNonneg
  have hDerivCoeffHouse : ∀ i e, Real.log (max 1 (house ((((derivative ParameterInputIndex).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * auxValue := by
    intro i e
    rw [coeff_derivative_eq, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * auxValue) := by
        have e1 : ((((i : 𝓞 F) + 1) * (ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((ParameterInputIndex.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_natCast, Real.exp_add]
        refine mul_le_mul ?_ (house_le_exp_of_log_max_le (hCoeffHouseLe (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_max_one_house_le_of_house_le_exp (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * auxValue := le_mul_of_one_le_right hNNonneg2 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hFormInt.deg]; omega), hZeroCoeff, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero2]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (normInAdjoinRoot G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (normInAdjoinRoot (chartTransform ParameterInputIndex) (derivative (chartTransform ParameterInputIndex))) = 0 := by
      rw [hEvalEq, hz, mul_zero]
    have hBoundApplied := height_bound_of_presentation2 hs hd hFormInt (L := (N + K0) * auxValue) (by positivity)
      (fun i e => (hCoeffHouseLe i e).trans hMulLeAdd) hDerivCoeffHouse hPairZeroOne hz' hw'
    rw [hRootConstEq]
    have h3 := mul_le_mul_of_nonneg_left hX1 hCrNonneg2
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * auxValue) = cr a N d + cr a N d * N * auxValue + cr a N d * K0 * auxValue := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * auxValue =
        cr a N d * auxValue + cr a N d * N * auxValue + cr a N d * K0 * auxValue + auxValue + J * auxValue + K0 * auxValue := by ring
    have hK0MulNonneg : (0 : ℝ) ≤ K0 * auxValue := mul_nonneg hKZeroNonneg hAuxNonneg
    rw [e2]
    linarith only [hTHeightLe, hBoundApplied, hJLogLe, h3, hLogTwoLeOne, hX1, e1, hK0MulNonneg]
  · right
    refine ⟨ParameterInputIndex, α₁, β₁, lamInt, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), hFormInt, hLiftedInputs,
      fun i e => (hCoeffHouseLe i e).trans hK0MulLe, hAlpha1House.trans hK0MulLe, hBeta1House.trans hK0MulLe, fun e => (hLamIntHouse e).trans hK0MulLe, hPairZeroOne,
      ?_, hEval2Eq, by linarith only [hTHeightLe, hJLogLe, hJMulLe], by linarith only [hDivHeightLe, hJLogLe, hJMulLe], hw'⟩
    rw [hEvalEq]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hDenomNeZero hDenomNeZero2)) hz

end admissibleDefect

end ArithmeticCore.D
