/- Reading edition
Factors differences of powers and bounds scaled divided differences of a polynomial by its
absolute value at an argument comparable to the scale.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2

namespace BoxSeparation

def powerDividedDifference2 (x y : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)

theorem pow_sub_pow_factor (x y : ℝ) (n : ℕ) : x ^ n - y ^ n = (x - y) * powerDividedDifference2 x y n := by
  rw [powerDividedDifference2, mul_comm, geom_sum₂_mul]

theorem scaled_power_divided_difference_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (n : ℕ) :
    M * |powerDividedDifference2 x y n| ≤ n * M ^ n := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  cases n with
  | zero => simp [powerDividedDifference2]
  | succ k =>
    have hsum : |powerDividedDifference2 x y (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * M ^ k := by
      rw [powerDividedDifference2]
      calc |∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k + 1 - 1 - i)|
          ≤ ∑ i ∈ Finset.range (k + 1), |x ^ i * y ^ (k + 1 - 1 - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (k + 1), M ^ k := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [abs_mul, abs_pow, abs_pow]
            calc |x| ^ i * |y| ^ (k + 1 - 1 - i) ≤ M ^ i * M ^ (k + 1 - 1 - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx i)
                    (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) (pow_nonneg hM i)
              _ = M ^ k := by rw [← pow_add]; congr 1; omega
        _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc M * |powerDividedDifference2 x y (k + 1)| ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k) :=
          mul_le_mul_of_nonneg_left hsum hM
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) := by ring

theorem scaled_divided_difference_le_eval {ι : Type*} (S : Finset ι) (c : ι → ℝ) (d : ι → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ i ∈ S, c i ≠ 0) (hd : Set.InjOn d S) :
    ∃ K T : ℝ, ∀ Y t₀ t₁ : ℝ, T ≤ Y → |t₀| ≤ Y → |t₁| ≤ Y → ρ * Y ≤ |t₁| →
      Y * |∑ i ∈ S, c i * powerDividedDifference2 t₀ t₁ (d i)| ≤ K * |∑ i ∈ S, c i * t₁ ^ d i| := by
  classical
  rcases S.eq_empty_or_nonempty with hS | hNonzero
  · exact ⟨0, 0, fun Y t₀ t₁ _ _ _ _ => by simp [hS]⟩
  obtain ⟨i₀, hi₀, hD⟩ := Finset.exists_mem_eq_sup S hNonzero d
  have hlt : ∀ i ∈ S.erase i₀, d i + 1 ≤ d i₀ := by
    intro i hi
    obtain ⟨hne', hiS⟩ := Finset.mem_erase.mp hi
    have hle : d i ≤ d i₀ := (Finset.le_sup hiS).trans hD.le
    have hNeAux : d i ≠ d i₀ := fun h =>
      hne' (hd (Finset.mem_coe.mpr hiS) (Finset.mem_coe.mpr hi₀) h)
    omega
  have hDegreeMax : ∀ i ∈ S, d i ≤ d i₀ := fun i hi => (Finset.le_sup hi).trans hD.le
  have ha : 0 < |c i₀| := abs_pos.mpr (hc i₀ hi₀)
  have hRhoPowerSign : 0 < ρ ^ d i₀ := pow_pos hρ _
  have hSumNonneg27 : 0 ≤ ∑ i ∈ S, |c i| * (d i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀),
    max 1 (max 1 (2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀|) / ρ), ?_⟩
  intro Y t₀ t₁ hT h₀ h₁ hYEstimate2
  have hYBound : 1 ≤ Y := (le_max_left _ _).trans hT
  have hMaxLeRhoY : max 1 (2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀|) ≤ ρ * Y := by
    have h := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hρ] at h
    linarith
  have htLower : 1 ≤ |t₁| := (le_max_left _ _).trans (hMaxLeRhoY.trans hYEstimate2)
  have hSq : 2 * (∑ i ∈ S.erase i₀, |c i|) / |c i₀| ≤ |t₁| :=
    (le_max_right _ _).trans (hMaxLeRhoY.trans hYEstimate2)
  have hInd2 : Y * |∑ i ∈ S, c i * powerDividedDifference2 t₀ t₁ (d i)|
      ≤ (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := by
    calc Y * |∑ i ∈ S, c i * powerDividedDifference2 t₀ t₁ (d i)|
        ≤ Y * ∑ i ∈ S, |c i * powerDividedDifference2 t₀ t₁ (d i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = ∑ i ∈ S, |c i| * (Y * |powerDividedDifference2 t₀ t₁ (d i)|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]
          ring
      _ ≤ ∑ i ∈ S, |c i| * (d i : ℝ) * Y ^ d i₀ := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := scaled_power_divided_difference_le h₀ h₁ (d i)
          have h2 : Y ^ d i ≤ Y ^ d i₀ := pow_le_pow_right₀ hYBound (hDegreeMax i hi)
          have h3 : (d i : ℝ) * Y ^ d i ≤ (d i : ℝ) * Y ^ d i₀ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          calc |c i| * (Y * |powerDividedDifference2 t₀ t₁ (d i)|) ≤ |c i| * ((d i : ℝ) * Y ^ d i) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ ≤ |c i| * ((d i : ℝ) * Y ^ d i₀) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
            _ = |c i| * (d i : ℝ) * Y ^ d i₀ := by ring
      _ = (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := by rw [Finset.sum_mul]
  have hLow4 : |c i₀| * (ρ * Y) ^ d i₀ / 2 ≤ |∑ i ∈ S, c i * t₁ ^ d i| := by
    have hsplit : c i₀ * t₁ ^ d i₀ + ∑ i ∈ S.erase i₀, c i * t₁ ^ d i
        = ∑ i ∈ S, c i * t₁ ^ d i := Finset.add_sum_erase S (fun i => c i * t₁ ^ d i) hi₀
    have hRb : |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
        ≤ (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := by
      calc |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |t₁| * ∑ i ∈ S.erase i₀, |c i * t₁ ^ d i| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ = ∑ i ∈ S.erase i₀, |c i| * |t₁| ^ (d i + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul, abs_pow, pow_succ]
            ring
        _ ≤ ∑ i ∈ S.erase i₀, |c i| * |t₁| ^ d i₀ :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htLower (hlt i hi)) (abs_nonneg _)
        _ = (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := by rw [Finset.sum_mul]
    have hTailSumLe : 2 * (∑ i ∈ S.erase i₀, |c i|) ≤ |c i₀| * |t₁| := by
      rw [div_le_iff₀ ha] at hSq
      linarith
    have hpos : 0 < |t₁| := by linarith
    have hpAux : 0 ≤ |t₁| ^ d i₀ := by positivity
    have hMainBound : |c i₀| * |t₁| ^ d i₀ / 2 ≤ |∑ i ∈ S, c i * t₁ ^ d i| := by
      rw [← hsplit]
      have hTriangle : |c i₀ * t₁ ^ d i₀| - |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |c i₀ * t₁ ^ d i₀ + ∑ i ∈ S.erase i₀, c i * t₁ ^ d i| := by
        have h := abs_sub_abs_le_abs_sub (c i₀ * t₁ ^ d i₀) (-∑ i ∈ S.erase i₀, c i * t₁ ^ d i)
        rwa [abs_neg, sub_neg_eq_add] at h
      have hc0 : |c i₀ * t₁ ^ d i₀| = |c i₀| * |t₁| ^ d i₀ := by rw [abs_mul, abs_pow]
      have h4 : |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
          ≤ |t₁| * (|c i₀| * |t₁| ^ d i₀ / 2) := by
        calc |t₁| * |∑ i ∈ S.erase i₀, c i * t₁ ^ d i|
            ≤ (∑ i ∈ S.erase i₀, |c i|) * |t₁| ^ d i₀ := hRb
          _ ≤ (|c i₀| * |t₁| / 2) * |t₁| ^ d i₀ := mul_le_mul_of_nonneg_right (by linarith) hpAux
          _ = |t₁| * (|c i₀| * |t₁| ^ d i₀ / 2) := by ring
      have h5 := le_of_mul_le_mul_left h4 hpos
      linarith
    have h6 : (ρ * Y) ^ d i₀ ≤ |t₁| ^ d i₀ :=
      pow_le_pow_left₀ (mul_pos hρ (by linarith)).le hYEstimate2 _
    have h7 := mul_le_mul_of_nonneg_left h6 ha.le
    linarith
  have hKPos : 0 ≤ 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀) :=
    div_nonneg (by linarith) (mul_pos ha hRhoPowerSign).le
  have hNeZero : |c i₀| * ρ ^ d i₀ ≠ 0 := (mul_pos ha hRhoPowerSign).ne'
  calc Y * |∑ i ∈ S, c i * powerDividedDifference2 t₀ t₁ (d i)|
      ≤ (∑ i ∈ S, |c i| * (d i : ℝ)) * Y ^ d i₀ := hInd2
    _ = 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀)
          * (|c i₀| * (ρ * Y) ^ d i₀ / 2) := by
        rw [mul_pow, div_mul_eq_mul_div, eq_div_iff hNeZero]
        ring
    _ ≤ 2 * (∑ i ∈ S, |c i| * (d i : ℝ)) / (|c i₀| * ρ ^ d i₀) * |∑ i ∈ S, c i * t₁ ^ d i| :=
        mul_le_mul_of_nonneg_left hLow4 hKPos

end BoxSeparation

end ArithmeticCore.Deduction2.BinaryValues2
