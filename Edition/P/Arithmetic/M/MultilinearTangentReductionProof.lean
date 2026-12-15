/- Reading edition
Proves the multilinear tangent-space reduction from the small tangent-frame bound,
finite-place discriminant bounds, and uniformizer existence, using p-adic value-group
discreteness and ceiling-exponential logarithm estimates.
-/

import P.Arithmetic.T.TangentReconstructionAndSpanningTests
import P.Arithmetic.F.FinitePlaceMultilinearCoordinateBounds
import P.Arithmetic.G.GlobalPlaceSumFromLocalLogBounds

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height Module Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Compatibility
open Fintype (card)

namespace Gluing

theorem padic_norm_le_one_or_eq_prime {p : ℕ} [Fact p.Prime] {r : ℚ} (h : padicNorm p r ≤ p) :
    padicNorm p r ≤ 1 ∨ padicNorm p r = p := by
  by_cases hr : r = 0
  · left
    simp [hr]
  rw [padicNorm.eq_zpow_of_nonzero hr] at h ⊢
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases le_or_gt (-padicValRat p r) 0 with h0 | h0
  · left
    exact zpow_le_one_of_nonpos₀ hp.le h0
  · right
    have h1 : -padicValRat p r ≤ 1 := by
      by_contra hc
      push_neg at hc
      have := zpow_lt_zpow_right₀ hp hc
      rw [zpow_one] at this
      linarith
    rw [show -padicValRat p r = 1 by omega, zpow_one]

theorem log_ceil_exp_le_add_one {Λ : ℝ} (hΛ : 0 ≤ Λ) : Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Λ + 1 := by
  have h1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hc : (⌈Real.exp Λ⌉₊ : ℝ) < Real.exp Λ + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hle : (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.exp (Λ + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos Λ]
  have hpos : (0 : ℝ) < ⌈Real.exp Λ⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  calc Real.log (⌈Real.exp Λ⌉₊ : ℝ) ≤ Real.log (Real.exp (Λ + 1)) := Real.log_le_log hpos hle
    _ = Λ + 1 := Real.log_exp _

end Gluing

open Gluing in
theorem local_bound_of_discriminant_and_uniformizer : LocalBoundFromDiscriminantAndUniformizer := by
  intro hP hU G hD g σ ν _ _ _ _ ρ hcard hρ F _ _ hdeg x v hT hx
  obtain ⟨s, -, u, hu, hSpan, -, hUpper⟩ := hD g (σ ⊕ ν) F x hcard hdeg hx
  have huAux2 : ∀ a, (u a ∘ Sum.inl) ᵥ* Matrix.of v = u a := fun a =>
    tangent_eq_vecMul_of_pderiv_sum_zero hT fun i => hu a (ρ i) (hρ i) (hT.1 i)
  have hσ : card σ ≤ g := le_trans (Nat.le_add_right (card σ) (card ν)) (by rw [← Fintype.card_sum]; exact hcard)
  rcases hSpan (card σ) hσ (Sum.inl ∘ (Fintype.equivFin σ).symm) with hE | hli
  · left
    exact exceptional_of_comp_equiv (Fintype.equivFin σ).symm hE
  right
  intro N k Ψ A B hΨ hcap hB hA hGramLower
  set e : Fin s → σ → F := fun a => u a ∘ Sum.inl with he
  have hVecMul : ∀ a, e a ᵥ* Matrix.of v = u a := fun a => huAux2 a
  have hLinIndep : LinearIndependent F fun t : σ => fun a => e a t := by
    have := hli.comp (Fintype.equivFin σ) (Fintype.equivFin σ).injective
    simpa [Function.comp_def, he] using this
  obtain ⟨a, hβ⟩ := exists_ne_zero_on_spanning_family Ψ hΨ (span_eq_top_of_columns_linear_independent hLinIndep)
  set β := Ψ fun i => e (a i) with hBetaDef
  set Λ : ℝ := (∑ l, ht (x l)) / (g + 1) with hΛ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLambdaNonneg : 0 ≤ Λ := by
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) hd.le
  obtain ⟨q, n, hw, hsum⟩ := hP F
  set M : ℕ := ⌈Real.exp Λ⌉₊ with hM
  have hM1 : Real.exp Λ ≤ M := Nat.le_ceil _
  have hMPos : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) hM1
  have hUpper4 : ∀ w : InfinitePlace F, A w ≤ N * Real.log M - Real.log (w β) := by
    intro w
    have hlog : ∀ i, UnitRatioBound w.1 x (((M : F)⁻¹ • e (a i)) ᵥ* Matrix.of v) := by
      intro i l
      show w _ ≤ 1
      rw [Matrix.smul_vecMul, hVecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul, map_inv₀,
        w.map_natCast]
      rw [inv_mul_le_iff₀ hMPos, mul_one]
      exact (hUpper.1 w (a i) l).trans hM1
    have h := hA w _ hlog
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      map_mul, map_pow, map_inv₀, w.map_natCast] at h
    have hBetaVal : 0 < w β := w.pos_iff.2 hβ
    have hScale29 : (0 : ℝ) < ((M : ℝ)⁻¹) ^ N := pow_pos (inv_pos.2 hMPos) _
    have hl := (Real.log_le_iff_le_exp (mul_pos hScale29 hBetaVal)).2 h
    rw [Real.log_mul hScale29.ne' hBetaVal.ne', Real.log_pow, Real.log_inv] at hl
    linarith
  have hDistLe15 : ∀ w : FinitePlace F, B w ≤ -Real.log (w β) + k * (n w * Real.log (q w : ℕ) -
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    intro w
    haveI : Fact (q w : ℕ).Prime := ⟨(q w).2⟩
    obtain ⟨hn, hVal2, hqBound3, hunit⟩ := hw w
    have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm (FinitePlace.maximalIdeal w)
      exact_mod_cast this
    have hNQ : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((q w : ℕ) : ℝ) ^ n w := by exact_mod_cast hqBound3
    have hqLower : w (((q w : ℕ)) : F) < 1 := by
      have := hVal2 ((q w : ℕ) : ℚ)
      rw [Rat.cast_natCast] at this
      rw [this, padicNorm.padicNorm_p_of_prime]
      have hqr : (1 : ℝ) < (q w : ℕ) := by exact_mod_cast (q w).2.one_lt
      refine pow_lt_one₀ (by positivity) ?_ hn.ne'
      push_cast
      exact inv_lt_one_of_one_lt₀ hqr
    obtain ⟨ρ', hMapSpec7, hRho2⟩ := hUpper.2 (q w)
    obtain ⟨π, hπ⟩ := hU F w
    have hr : ∀ a', w ((ρ' a' : ℚ) : F) ≤ 1 ∨ w ((ρ' a' : ℚ) : F) = ((q w : ℕ) : ℝ) ^ n w := by
      intro a'
      rw [hVal2]
      rcases padic_norm_le_one_or_eq_prime (hMapSpec7 a') with h1 | h1
      · left
        exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast h1)
      · right
        rw [h1, Rat.cast_natCast]
    have hc : ∀ l, ∃ c : F, w c ≤ 1 ∧ (w (x l) = 1 → w c ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
        ∀ a', w ((e a' ᵥ* Matrix.of v) l / x l - c * ((ρ' a' : ℚ) : F)) ≤ 1 := by
      intro l
      obtain ⟨c, hc1, hcu, hca⟩ := hRho2 w hqLower l
      refine ⟨c, hc1, fun h => hunit c (hcu h), fun a' => ?_⟩
      rw [hVecMul]
      exact hca a'
    have hloc := finite_place_multilinear_bound w x (Matrix.of v) e (fun a' => ((ρ' a' : ℚ) : F)) _ π hN1 hNQ hπ hr hc Ψ hcap
      (B w) (hGramLower w) a
    have hBetaVal : 0 < w β := FinitePlace.pos_iff.2 hβ
    have hQp : (0 : ℝ) < ((q w : ℕ) : ℝ) ^ n w := pow_pos (by exact_mod_cast (q w).2.pos) _
    have hMp : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (by linarith)
    have hl := Real.log_le_log hBetaVal hloc
    rw [Real.log_mul (pow_pos (mul_pos hQp hMp) _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_mul hQp.ne' hMp.ne', Real.log_inv, Real.log_pow] at hl
    linarith
  have hDegree := val_sum_le_log_card _ _ hsum hβ k (N * Real.log M) A B hB hUpper4 hDistLe15
  refine hDegree.trans ?_
  have hLambdaEq4 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / (g + 1) := by
    rw [hΛ, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']
  have hLogM2 := log_ceil_exp_le_add_one hLambdaNonneg
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have : (finrank ℚ F : ℝ) * (N * Real.log M) ≤ N * ((finrank ℚ F : ℝ) * Λ + finrank ℚ F) := by
    have := mul_le_mul_of_nonneg_left hLogM2 (mul_nonneg hd.le hN)
    nlinarith
  rw [hLambdaEq4] at this
  linarith

end ArithmeticCore.TangentBounds
