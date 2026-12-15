/- Reading edition
Scales tangent directions by the prime to control logarithmic derivatives and combines
normalized valuation identities with determinant estimates for small primes.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField IsDedekindDomain ArithmeticCore.One ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

namespace SmallPrimeDetAssembly

theorem log_deriv_direction_sum_mul {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * directionalLogDeriv t (v b) f := by
  simp only [directionalLogDeriv, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padic_norm_le_one_of_val_nonneg3 {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem padic_norm_scaled_log_deriv_le_one {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : AdaptedLogTangentData d s e x₀ v x V) (a : Fin s) (hC : HasPadicCorrection q x ((C * V) a)) :
    ∀ f ∈ reflectedAuxiliaryList (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (directionalLogDeriv (lmulCharpolyCoeffs d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have hMulApply : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [hMulApply, log_deriv_direction_sum_mul]
  by_cases h0 : MvPolynomial.eval (lmulCharpolyCoeffs d x₀) f = 0
  · simp [directionalLogDeriv, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * directionalLogDeriv (lmulCharpolyCoeffs d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padic_norm_le_one_of_val_nonneg3 (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padic_norm_le_one_of_val_nonneg3 hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem normalized_ord_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) : normalizedValue2 w q (y * z) = normalizedValue2 w q y + normalizedValue2 w q z := by
  unfold normalizedValue2 ord2
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem ord_ne_zero_of_over {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    ord2 w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have hNonzero : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log hNonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold ord2
  omega

theorem normalized_ord_prime_pow {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) (s : ℕ) :
    normalizedValue2 w q ((q : L) ^ s) = s := by
  have h : (ord2 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (ord_ne_zero_of_over hw)
  have hp : ord2 w ((q : L) ^ s) = s * ord2 w (q : L) := by
    unfold ord2
    rw [map_pow, WithZero.log_pow]
    ring
  unfold normalizedValue2
  rw [hp]
  push_cast
  field_simp

end SmallPrimeDetAssembly

open SmallPrimeDetAssembly in
theorem small_prime_det_assembly : SmallPrimeDetAssembly := by
  intro _ hMSq hPIn hStandard F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw hMBound hC hM
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := residueRatioMatrix x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, hPowNeZero, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (residueRatioMatrix x₀ ψ (C * v)).det ≠ 0 := by
    rw [hMSq]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hMBound
  have hDetEq : N.det = (q : L) ^ s * (residueRatioMatrix x₀ ψ (C * v)).det := by
    rw [hN, hMSq, hMSq, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      localContribution (normalizedValue2 w q) (ψ a' x₀) - K - 0 ≤ normalizedValue2 w q (N a a') := by
    intro a a' hNonzero
    have hFactor : residueRatio x₀ ((C' * v) a) ≠ 0 := fun h0 => hNonzero (by simp [hN, residueRatioMatrix, h0])
    have hMulApply : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := hPowNeZero (C' a)
    rw [← hMulApply] at hγ
    have hb := (hPIn F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ hFactor
      (padic_norm_scaled_log_deriv_le_one hG a (hM a))).1
    simpa [hN, residueRatioMatrix] using hb
  have hMainBound := hStandard L w q s N (fun a' => localContribution (normalizedValue2 w q) (ψ a' x₀) - K) (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [hDetEq]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [hDetEq, normalized_ord_mul w q (pow_ne_zero _ hq) hD0, normalized_ord_prime_pow hw] at hMainBound
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hMainBound
  linarith

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
