/- Reading edition
Sums coefficients over three-step cone families and combines tensor power estimates with
exponential decay to obtain an asymptotic restriction under explicit numerical hypotheses.
-/

module

public import P.Auxiliary.M.MultiplicityFamilyExpansion

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace ThreeStepRestriction

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (CellSide → Q) → ℚ}
  {Y₁ Y₂ : ExtendedGridPoint m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def secondaryExponentRate (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem secondaryExponentRate_nonneg (hε : 0 ≤ ε) (hRhoPos5 : 1 ≤ ϱ) : 0 ≤ secondaryExponentRate ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast hRhoPos5)
  unfold secondaryExponentRate
  positivity

def ImportedBelow (ε : ℝ) (q : ℕ) (L : Fin 3 → (CellSide → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : StepBounds (2 * m * h) k) (F : TensorValuation (ExtendedGridPoint m)),
    F.val (mkLabeled (boundaryTensorWithDiagonal q (glue2 L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled T₁ id) + gluingError ε q p * F.val (mkLabeled T₂ id)

theorem sum_normalized_cone_weights (hm : 0 < m) (hh : 0 < h) {ω : Fin j → StepBounds (2 * m * h) (k * ϱ)}
    (hω : ∑ i, totalMultiplicity (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (totalMultiplicity (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_secondary_coefficients (hh : 0 < h) {ω : Fin j → StepBounds (2 * m * h) (k * ϱ)}
    (hω : ∑ i, totalMultiplicity (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, gluingError ε q (ω i) = secondaryExponentRate ε m q ϱ * (h * k * j : ℕ) := by
  simp only [gluingError, secondaryExponentRate, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem combined_error_le_geometric (hL : Split2 L e b) (hSmallProduct2 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) hSmallProduct2 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem eventually_tensorPower_estimate (hL : Split2 L e b) (hSmallProduct2 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤
    1 / 2) (hB : ImportedBelow ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      secondaryExponentRate ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        BoundedExpansion θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensor2 (scale2 α T₁) (scale2 β T₂)) := by
  obtain ⟨r, hr⟩ := eventually_bigTensor_heightSumDecomp (fun p : StepBounds (2 * m * h) (k * (ρ + 2)) =>
      boundaryTensorWithDiagonal q (glue2 L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => totalMultiplicity p / (2 * m * h : ℕ)) (gluingError ε q) (fun _ => by positivity) (gluingError_nonneg hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, hThetaProp⟩ := exists_approx_sum_multiplicity (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (boundedExpansion_of_sum_decomp (J := Real.exp j) _ _ (fun τ hτ =>
      ?_) θ₁ Z hThetaProp).mono (combined_error_le_geometric hL hSmallProduct2 hN) ?_ le_rfl
  · obtain ⟨ω, hFixOmega, hω⟩ := exists_step_bounds_extension (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [hFixOmega] using hj ω α β (by rwa [sum_normalized_cone_weights hm hh hω]) (by rwa [sum_secondary_coefficients hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (card_admissibleMultiplicity_le ..) (Real.exp_pos _).le

theorem two_div_pow_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem div_succ_rounding_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem asympRestricts_of_cone_bounds [Nonempty Q] (hL : Split2 L e b) (hSmallProduct2 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : ImportedBelow ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : secondaryExponentRate ε m q (ρ + 2) + 1 ≤ β) :
    AsympRestricts GrowthClass.allFunctions (lineDiagonalTensor m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) →
        Q)) (tensor2 (scale2 (2 * m + 1) T₁) (scale2 β T₂)) := by
  refine asympRestricts_of_bounded_expansion ((h₁.1.scale2 _).tensor2 (h₂.1.scale2 _)) fun η hη C hC => ?_
  obtain ⟨h, hh, hTwoCLeH⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := exists_log_le_linear (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := eventually_tensorPower_estimate hL hSmallProduct2 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ secondaryExponentRate ε m q (ρ + 2) := secondaryExponentRate_nonneg hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_linear_le_exp (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + secondaryExponentRate ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn hFieldEstimate2 hEventualBound hEventualEstimate θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := div_succ_rounding_bounds hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have hTwoJLe : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have hNNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := exists_tensorPow_reduction (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : IntRestricts (tensor2 (scale2 (n * (2 * m + 1)) T₁) (scale2 (n * β) T₂)) (scale2 n (tensor2 (scale2 (2 *
      m + 1) T₁) (scale2 β T₂))) :=
    ((tensorPow_mul T₁ n _).1.tensor2 (tensorPow_mul T₂ n β).1).trans (tensorPow_tensor _ _ n).2
  refine ((boundedExpansion_of_pullback happ (fun _ => s) hs).right (hres.toHeightRestricts2 le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact two_div_pow_le_exp_neg (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right hTwoCLeH hNNonneg])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans hFieldEstimate2)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end ThreeStepRestriction

end AuxiliaryTheory
