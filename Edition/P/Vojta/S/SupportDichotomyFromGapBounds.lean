/- Reading edition
Combines logarithmic derivative matrix reconstruction with archimedean and p-adic pairing
estimates to derive a support dichotomy from gap bounds.
-/

module
public import P.Vojta.A.AdelicLogTangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.AbcCriteria
open Fintype (card)

namespace SmallCombinationOrRowTransformReduction

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem vecMul_log_deriv_matrix_apply (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* ratioMinorMatrix x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [ratioMinorMatrix, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem log_deriv_ratio_reconstruction (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (ratioMinorMatrix x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* ratioMinorMatrix x V I) b * (((ratioMinorMatrix x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* ratioMinorMatrix x V I) ᵥ* ((ratioMinorMatrix x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem dotProduct_eq_sum_change_basis (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem transpose_mul_entry_eq_vecMul (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem transpose_mul_row_eq_vecMul (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem padic_norm_sum_mul_le_one (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_sum_mul_le_card_mul2 (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem place_norm_some_eq_padic_norm2 (q : Nat.Primes) (z : ℚ) : placeNorm (some q) z = (padicNorm q z : ℝ) := rfl

theorem placeNorm_prime_le_one_iff (q : Nat.Primes) (z : ℚ) : placeNorm (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [place_norm_some_eq_padic_norm2, ← Rat.cast_one, Rat.cast_le]

theorem placeNorm_none_eq_abs (z : ℚ) : placeNorm none z = |(z : ℝ)| := rfl

theorem row_indep_mul_of_det_ne_zero {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem card_cast_le_two_pow_card : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end SmallCombinationOrRowTransformReduction

open SmallCombinationOrRowTransformReduction in
theorem support_dichotomy_from_gap_bounds : SmallCombinationOrRowTransformReduction := by
  intro slot_optional_label_card_le short exists_slot_bound hWeighted3 ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, hMiFinite, hM⟩, -⟩ := exists_slot_bound ι x hx
  have hLabelBound : ∀ w (z : ℚ), stages2.stageFactor w z = placeNorm w z := slot_optional_label_card_le.1
  choose I hI hDiscFactor using fun q : Nat.Primes => hWeighted3 ℚ ι κ (stages2.stageFactor (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (row_indep_mul_of_det_ne_zero hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, hI0Spec⟩ := hWeighted3 ℚ ι κ (stages2.stageFactor none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => ratioMinorMatrix (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := ratioMinorMatrix x V I₀ with hLogEstimate
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), WittCoeffFiltrationBound2 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [placeNorm_prime_le_one_iff, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, vecMul_log_deriv_matrix_apply, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), log_deriv_ratio_reconstruction _ _ _ (hI q)]
      refine padic_norm_sum_mul_le_one q _ _ h fun b => ?_
      have := hDiscFactor q b l
      rwa [hLabelBound, placeNorm_prime_le_one_iff] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((hMiFinite.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (ratioMinorMatrix (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, hThetaPos14, hTheta33, hBound92⟩ | ⟨e, he0, heq, preliminary_input_proof⟩
  · left
    refine ⟨θ, hThetaPos14, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [dotProduct_eq_sum_change_basis L₀ hI₀, placeNorm_none_eq_abs]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [hLogEstimate, vecMul_log_deriv_matrix_apply]
        exact hc (I₀ b)
      refine (abs_sum_mul_le_card_mul2 _ _ zero_le_one hc' hBound92).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right card_cast_le_two_pow_card hε'.le
        _ = ε := by field_simp
    · show placeNorm (some q) (c ⬝ᵥ θ) ≤ 1
      rw [dotProduct_eq_sum_change_basis (L q) (hI q), placeNorm_prime_le_one_iff]
      exact padic_norm_sum_mul_le_one q _ _ ((hball q c).1 hc) (hTheta33 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [transpose_mul_row_eq_vecMul]
    rcases w with _ | q
    · intro l
      rw [placeNorm_none_eq_abs, log_deriv_ratio_reconstruction x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← transpose_mul_entry_eq_vecMul]; exact preliminary_input_proof k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := hI0Spec k l
        rwa [hLabelBound, placeNorm_none_eq_abs] at this
      refine (abs_sum_mul_le_card_mul2 _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact card_cast_le_two_pow_card
        _ = 12 ^ card κ / ε := by rw [h12]
    · show WittCoeffFiltrationBound2 (some q) 1 x _
      rw [hball]
      intro k
      rw [← transpose_mul_entry_eq_vecMul]
      exact heq q k b

end ArithmeticCore.V.AtlasAssembly
