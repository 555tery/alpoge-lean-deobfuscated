/- Reading edition
Combines normalized valuation identities, logarithmic derivative transformations and local
estimates to deduce the determinant bound for large primes.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField IsDedekindDomain ArithmeticCore.One ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

namespace LargePrimeDetAssembly

section NumberFieldSection
variable {L : Type} [Field L] [NumberField L]

theorem ord_mul4 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    ord2 w (y * z) = ord2 w y + ord2 w z := by
  unfold ord2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem ord_pos_of_over2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) : 0 < ord2 w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have hNonzero : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log hNonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold ord2
  omega

theorem normalized_ord_prime_mul {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    normalizedValue2 w q ((q : L) * y) = 1 + normalizedValue2 w q y := by
  have hqNe : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < ord2 w (q : L) := by exact_mod_cast ord_pos_of_over2 hq
  unfold normalizedValue2
  rw [ord_mul4 w hqNe hy]
  push_cast
  field_simp

theorem normalized_ord_eq_zero_of_valuation_eq_one2 {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) : normalizedValue2 w q y = 0 := by
  simp [normalizedValue2, ord2, h]

theorem local_contribution_eq_zero_of_units {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : localContribution (normalizedValue2 w q) y = 0 := by
  simp [localContribution, normalized_ord_eq_zero_of_valuation_eq_one2 q h₀, normalized_ord_eq_zero_of_valuation_eq_one2 q h₁]

theorem valuation_map_eq_one_of_valuation_eq_one {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L) (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) := not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end NumberFieldSection

theorem local_prime_defect_nonneg {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) :
    0 ≤ localPrimeDefect P q x₀ := by
  unfold localPrimeDefect
  split_ifs
  · have h : (1 : ℝ) / (ord2 P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (ord2 P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padic_norm_le_one_of_val_nonneg4 {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le) (neg_nonpos.2 ht)

theorem padic_norm_prime_mul_lt_one_of_val_nonneg {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padic_norm_le_one_of_val_nonneg4 (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem log_deriv_direction_sum_mul2 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : directionalLogDeriv t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * directionalLogDeriv t (v b) f := by
  unfold directionalLogDeriv
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem log_deriv_direction_smul {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv t (r • u) f = r * directionalLogDeriv t u f := by
  unfold directionalLogDeriv
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem log_deriv_matrix_mul_eq_div_coord {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = directionalLogDeriv t (v b) f) (a : Fin s) :
    directionalLogDeriv t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, log_deriv_direction_sum_mul2]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end LargePrimeDetAssembly

open LargePrimeDetAssembly in
theorem large_prime_det_assembly : LargePrimeDetAssembly := by
  intro hProdAux hSL hMSq hPIn hStandard F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw hqAux hP hValAux hC hrows
  obtain ⟨hd, hx0, hx1, -, hGProp, hsym⟩ := hG
  rcases s with _ | n
  · simp [normalizedValue2, ord2]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, hAuxMatrix, ⟨c, hc, hcEq⟩, hint⟩ := hProdAux ι n q x V C hw.1 hrows
  have hDetEq : (residueRatioMatrix x₀ ψ (C * v)).det = (residueRatioMatrix x₀ ψ (C' * v)).det := by
    rw [hMSq, hMSq, hAuxMatrix]
  have hDetNe : (residueRatioMatrix x₀ ψ (C' * v)).det ≠ 0 := by
    rw [hMSq, hAuxMatrix]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hValAux
  have hsum : ∑ a, ∑ a', (if a = a₀ then localPrimeDefect (P a') q x₀ else 0) = ∑ a', localPrimeDefect (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [hDetEq, Finset.sum_sub_distrib, ← hsum]
  refine hStandard L w q (n + 1) _ (fun a' => localContribution (normalizedValue2 w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then localPrimeDefect (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [local_prime_defect_nonneg _ _ _, le_rfl]) ?_ hDetNe
  intro a a' hNonzero
  simp only [residueRatioMatrix, Matrix.of_apply] at hNonzero ⊢
  have hRatioNeZero : residueRatio x₀ ((C' * v) a) ≠ 0 := fun h => hNonzero (by rw [h, map_zero])
  have hMulApply : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at hcEq
    have hRatioZero : residueRatio x₀ (0 : Fin d → ℚ) = 0 := by simpa using hSL F d x₀ 1 0 0
    have hRatioSmul : residueRatio x₀ ((q : ℚ) • (C' * v) a) = (q : F) * residueRatio x₀ ((C' * v) a) := by
      simpa [hRatioZero] using hSL F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (residueRatio x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (residueRatio x₀ ((C' * v) a)) := by
      rw [hRatioSmul, map_mul, map_natCast]
    have hSmulNeZero : residueRatio x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [hRatioSmul]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) hRatioNeZero
    have hValSucc : normalizedValue2 w q (ψ a' (residueRatio x₀ ((q : ℚ) • (C' * v) a))) = 1 + normalizedValue2 w q (ψ a' (residueRatio x₀ ((C' * v) a))) := by
      rw [hψ, normalized_ord_prime_mul hw hNonzero]
    obtain ⟨γ, hγ⟩ := hGProp ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f ≠ 0 →
        padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have hPadicEq : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [log_deriv_direction_smul, log_deriv_matrix_mul_eq_div_coord _ C' v x V f l hl, ← hPadicEq]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padic_norm_prime_mul_lt_one_of_val_nonneg (hcEq l)
    have hint' : ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f = 0
      · simp [directionalLogDeriv, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans (padic_norm_le_one_of_val_nonneg4 hc)
      calc padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((directionalLogDeriv (lmulCharpolyCoeffs d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f)) := by rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have hValBound := hPIn F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ hSmulNeZero hint'
    unfold localPrimeDefect
    split_ifs with hunit
    · have hw0 := valuation_map_eq_one_of_valuation_eq_one (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_map_eq_one_of_valuation_eq_one (ψ a') (P a') w (hP a') hunit.2
      rw [local_contribution_eq_zero_of_units q hw0 hw1]
      have h := hValBound.2.2 hqAux ((q : ℚ) * c) (padic_norm_le_one_of_val_nonneg4 hc) hcong hw0 (P a') (hP a')
      rw [hValSucc] at h
      linarith
    · have h := hValBound.2.1 hqAux
      rw [hValSucc] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := hGProp (C' a)
    rw [← hMulApply] at hγ
    rw [sub_zero]
    refine (hPIn F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ hRatioNeZero ?_).2.1 hqAux
    intro f hf
    by_cases h0 : MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f = 0
    · simp [directionalLogDeriv, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [log_deriv_matrix_mul_eq_div_coord _ C' v x V f l hl]
    exact padic_norm_le_one_of_val_nonneg4 (hint a ha l)

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
