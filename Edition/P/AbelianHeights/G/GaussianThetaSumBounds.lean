/- Reading edition
Bounds polynomially weighted Gaussian lattice sums uniformly in the shift, and deduces
that weighted theta sums over reduced Siegel matrices are bounded, with exponential decay
when shifts avoid integers.
-/

module
public import P.AbelianHeights.T.ThetaSeriesSummability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private def weightedShiftedGaussian (k : ℕ) (δ : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) : ℝ :=
  (1 + ∑ j, |(n j : ℝ) + a j|) ^ k * Real.exp (-δ * ∑ j, ((n j : ℝ) + a j) ^ 2)

private theorem gaussianTerm_nonneg (k : ℕ) (δ : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) :
    0 ≤ weightedShiftedGaussian k δ a n :=
  mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le

private theorem gaussianTerm_fract_shift (k : ℕ) (δ : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) :
    weightedShiftedGaussian k δ a n = weightedShiftedGaussian k δ (fun j => Int.fract (a j)) (n + fun j => ⌊a j⌋) := by
  have h : ∀ j, ((n + fun j => ⌊a j⌋) j : ℝ) + Int.fract (a j) = (n j : ℝ) + a j := by
    intro j
    simp only [Pi.add_apply, Int.cast_add]
    linarith [Int.floor_add_fract (a j)]
  simp only [weightedShiftedGaussian, h]

private theorem gaussianTerm_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) {a : Fin g → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j < 1)
    (n : Fin g → ℤ) :
    weightedShiftedGaussian k δ a n ≤ Real.exp (k * g + δ * g) *
      Real.exp (-(δ / 2) * ∑ j, (n j : ℝ) ^ 2 + k * ∑ j, |(n j : ℝ)|) := by
  have hS : ∑ j, |(n j : ℝ) + a j| ≤ ∑ j, |(n j : ℝ)| + g := by
    have : ∑ j, |(n j : ℝ) + a j| ≤ ∑ j, (|(n j : ℝ)| + 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := abs_add_le (n j : ℝ) (a j)
      have : |a j| ≤ 1 := by rw [abs_of_nonneg (ha j).1]; exact (ha j).2.le
      linarith
    simpa [Finset.sum_add_distrib] using this
  have hQ : ∑ j, (n j : ℝ) ^ 2 / 2 - g ≤ ∑ j, ((n j : ℝ) + a j) ^ 2 := by
    have : ∑ j, ((n j : ℝ) ^ 2 / 2 - 1) ≤ ∑ j, ((n j : ℝ) + a j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg ((n j : ℝ) + 2 * a j), (ha j).1, (ha j).2]
    simpa [Finset.sum_sub_distrib] using this
  have hPowLeExpSum : (1 + ∑ j, |(n j : ℝ) + a j|) ^ k ≤ Real.exp (k * ∑ j, |(n j : ℝ) + a j|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (∑ j, |(n j : ℝ) + a j|)]) k
  have hk : (k : ℝ) * ∑ j, |(n j : ℝ) + a j| ≤ k * (∑ j, |(n j : ℝ)| + g) :=
    mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k)
  have hd : δ * (∑ j, (n j : ℝ) ^ 2 / 2 - g) ≤ δ * ∑ j, ((n j : ℝ) + a j) ^ 2 :=
    mul_le_mul_of_nonneg_left hQ hδ.le
  calc weightedShiftedGaussian k δ a n
      ≤ Real.exp (k * ∑ j, |(n j : ℝ) + a j|) * Real.exp (-δ * ∑ j, ((n j : ℝ) + a j) ^ 2) :=
        mul_le_mul_of_nonneg_right hPowLeExpSum (Real.exp_pos _).le
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        rw [← Finset.sum_div] at hd
        linarith

private theorem gaussianTerm_summable_bounded (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ a : Fin g → ℝ, Summable (weightedShiftedGaussian k δ a) ∧ ∑' n, weightedShiftedGaussian k δ a n ≤ C := by
  have hG : Summable fun n : Fin g → ℤ => Real.exp (k * g + δ * g) *
      Real.exp (-(δ / 2) * ∑ j, (n j : ℝ) ^ 2 + k * ∑ j, |(n j : ℝ)|) := by
    have := summable_poly_gaussian (g := g) 0 (half_pos hδ) one_ne_zero k 0
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, Pi.zero_apply, zero_add] at this
    exact this.mul_left _
  have hfr : ∀ a : Fin g → ℝ, ∀ j, 0 ≤ Int.fract (a j) ∧ Int.fract (a j) < 1 :=
    fun a j => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  refine ⟨∑' n : Fin g → ℤ, Real.exp (k * g + δ * g) *
      Real.exp (-(δ / 2) * ∑ j, (n j : ℝ) ^ 2 + k * ∑ j, |(n j : ℝ)|), fun a => ?_⟩
  have hs' : Summable (weightedShiftedGaussian k δ fun j => Int.fract (a j)) :=
    Summable.of_nonneg_of_le (gaussianTerm_nonneg k δ _) (gaussianTerm_le k hδ (hfr a)) hG
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight fun j => ⌊a j⌋
  have heq : weightedShiftedGaussian k δ a = (weightedShiftedGaussian k δ fun j => Int.fract (a j)) ∘ e :=
    funext fun n => gaussianTerm_fract_shift k δ a n
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (e.summable_iff (f := weightedShiftedGaussian k δ fun j => Int.fract (a j))).mpr hs'
  · rw [heq]
    change ∑' n, (weightedShiftedGaussian k δ fun j => Int.fract (a j)) (e n) ≤ _
    rw [e.tsum_eq (weightedShiftedGaussian k δ fun j => Int.fract (a j))]
    exact hs'.tsum_le_tsum (gaussianTerm_le k hδ (hfr a)) hG

private theorem norm_tupleWeight_le (s : Multiset (Fin g)) (u : Fin g → ℝ) :
    ‖multisetMonomial s u‖ ≤ (1 + ∑ j, |u j|) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetMonomial]
  | cons i s ih =>
    have hi : |u i| ≤ 1 + ∑ j, |u j| := by
      have := Finset.single_le_sum (f := fun j => |u j|) (fun j _ => abs_nonneg (u j))
        (Finset.mem_univ i)
      linarith
    have : multisetMonomial (i ::ₘ s) u = (u i : ℂ) * multisetMonomial s u := by
      simp [multisetMonomial]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, Multiset.card_cons, pow_succ']
    exact mul_le_mul hi ih (norm_nonneg _) (by positivity)

private theorem norm_thetaTerm2 (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖thetaExpTerm τ (fun j => (b j : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [norm_thetaTerm]
  simp [Complex.ofReal_im]

private theorem IsReducedSiegel.sq_norm_le_imQuadForm {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsReducedSiegel c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

theorem weightedThetaSum_bounded (s : Multiset (Fin g)) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∀ a b : Fin g → ℝ,
      ‖weightedShiftedThetaSum s τ a fun j => (b j : ℂ)‖ ≤ C := by
  have hδ : 0 < Real.pi * c ^ 2 := by positivity
  obtain ⟨C, hC⟩ := gaussianTerm_summable_bounded (g := g) (Multiset.card s) hδ
  refine ⟨C, fun τ hτ a b => ?_⟩
  have hle : ∀ n : Fin g → ℤ, ‖multisetMonomial s (fun j => n j + a j) *
      thetaExpTerm τ (fun j => (b j : ℂ)) (fun j => n j + a j)‖ ≤
        weightedShiftedGaussian (Multiset.card s) (Real.pi * c ^ 2) a n := by
    intro n
    rw [norm_mul, norm_thetaTerm2]
    refine mul_le_mul (norm_tupleWeight_le s _) ?_ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp]
    have := IsReducedSiegel.sq_norm_le_imQuadForm hc hτ fun j => (n j : ℝ) + a j
    nlinarith [Real.pi_pos]
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle (hC a).1
  exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hle (hC a).1).trans (hC a).2)

theorem thetaSum_exp_decay (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∀ a b : Fin g → ℝ,
      (∀ (j : Fin g) (n : ℤ), 1 / 4 ≤ |(n : ℝ) + a j|) →
        ‖weightedShiftedThetaSum 0 τ a fun j => (b j : ℂ)‖ ≤ C * Real.exp (-c' * imaginaryTrace2 τ) := by
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  obtain ⟨C, hC⟩ := gaussianTerm_summable_bounded (g := g) 0 hδ
  refine ⟨C, Real.pi * c / 32, by positivity, fun τ hτ a b ha => ?_⟩
  set E := Real.exp (-(Real.pi * c / 32) * imaginaryTrace2 τ) with hE
  have hle : ∀ n : Fin g → ℤ, ‖multisetMonomial 0 (fun j => n j + a j) *
      thetaExpTerm τ (fun j => (b j : ℂ)) (fun j => n j + a j)‖ ≤
        E * weightedShiftedGaussian 0 (Real.pi * c ^ 2 / 2) a n := by
    intro n
    have hw : multisetMonomial (0 : Multiset (Fin g)) (fun j => n j + a j) = 1 := by simp [multisetMonomial]
    rw [hw, one_mul, norm_thetaTerm2, hE, weightedShiftedGaussian, pow_zero, one_mul, ← Real.exp_add,
      Real.exp_le_exp]
    have hY := hτ.2.1 fun j => (n j : ℝ) + a j
    have hj : ∀ j, c / 32 * (τ j j).im + c ^ 2 / 2 * ((n j : ℝ) + a j) ^ 2 ≤
        c * ((τ j j).im * ((n j : ℝ) + a j) ^ 2) := by
      intro j
      have h1 : 1 / 16 ≤ ((n j : ℝ) + a j) ^ 2 := by
        have := ha j (n j)
        nlinarith [sq_abs ((n j : ℝ) + a j), abs_nonneg ((n j : ℝ) + a j)]
      have h2 := hτ.2.2.1 j
      nlinarith [mul_nonneg (mul_nonneg hc.le (by linarith : (0 : ℝ) ≤ (τ j j).im))
        (by linarith : (0 : ℝ) ≤ ((n j : ℝ) + a j) ^ 2 - 1 / 16),
        mul_nonneg (mul_nonneg hc.le (sq_nonneg ((n j : ℝ) + a j)))
          (by linarith : (0 : ℝ) ≤ (τ j j).im - c)]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [imaginaryTrace2]
    nlinarith [Real.pi_pos]
  have hG : Summable fun n => E * weightedShiftedGaussian 0 (Real.pi * c ^ 2 / 2) a n := (hC a).1.mul_left E
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hG
  calc ‖weightedShiftedThetaSum 0 τ a fun j => (b j : ℂ)‖
      ≤ ∑' n, E * weightedShiftedGaussian 0 (Real.pi * c ^ 2 / 2) a n :=
        (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hG)
    _ = E * ∑' n, weightedShiftedGaussian 0 (Real.pi * c ^ 2 / 2) a n := tsum_mul_left
    _ ≤ E * C := mul_le_mul_of_nonneg_left (hC a).2 (Real.exp_pos _).le
    _ = C * E := mul_comm _ _

end ArithmeticCore.AbelianHeights2
