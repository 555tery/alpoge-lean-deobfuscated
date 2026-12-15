/- Reading edition
Establishes number field constant and logarithmic norm estimates, derives bounded product
relations from integral remainders, and combines graph data hypotheses to obtain
coordinate bounds.
-/

import P.NumberFields.G.GraphWittFamilyHeightSetup
import P.Arithmetic.S.SquarefreeFormHeightAndShearStatements
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def logApproximationFactor (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * idealApproximationConstant F)

def fieldComplexity (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDiscriminant F

def shearedFormValue {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : witnessIndex r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (shearPolynomial j G)

def NumberFieldConstantBounds : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDiscriminant F ∧ 2 ≤
    idealApproximationConstant F ∧
  logApproximationFactor F ≤ 2 * fieldComplexity F ∧ 1 ≤ fieldComplexity F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def LogNormProperties : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ logNorm2 x ∧ logNorm2 x ≤ logHouse x ∧ logNorm2 (x * y) = logNorm2 x + logNorm2 y ∧
  (∀ k : ℕ, logNorm2 (x ^ k) = k * logNorm2 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm2 x

def ShearThresholdBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ heightThreshold7 q r F H

def BalancedIntegralPairExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F

def PowerScalingExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ logHouse s₀ ≤ 2 * logApproximationFactor F ∧
    r * logHouse β ≤ logHouse y - logNorm2 y + r * logApproximationFactor F ∧ logHouse (y * ζ ^ r) ≤ logNorm2 y + 2 * r * logApproximationFactor F

def BoundedPowerDecomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    logHouse n₀ ≤ (r ^ 4 + 1) * logApproximationFactor F ∧ logHouse y' ≤ logHouse y + (r ^ 4 + 1) * logApproximationFactor F ∧
    (∀ j, logHouse (u j) ≤ logNorm2 y + logApproximationFactor F) ∧ logHouse (∏ j, u j ^ (ex r j - 1)) ≤
        logNorm2 y + r ^ 4 * logApproximationFactor F ∧
    (1 - 2 / (r : ℝ)) * logNorm2 y - ArithmeticCore.F.logRadical (Ideal.span {y}) / finrank ℚ F ≤
      logNorm2 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def BoundedProductRelation : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    logHouse ζ' ≤ logHouse φ + logApproximationFactor F ∧ logHouse ρ' ≤ logHouse β + logHouse s₀ + logApproximationFactor F

def BoundedLinearCombination : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ logHouse M ≤ 2 * logApproximationFactor F ∧ logHouse t' ≤ logHouse x + logApproximationFactor F ∧
    logHouse s' ≤ logHouse y + 3 * logApproximationFactor F

def BoundedShearedPairExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ StatementData.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (shearPolynomial j G) ≠ 0 ∧ eval ![x, y] (shearPolynomial j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      StatementData.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    logHouse x ≤ StatementData.ht ((a : F) / b) + logApproximationFactor F + Real.log (finrank ℚ F + q + 1) ∧
    logHouse y ≤ StatementData.ht ((a : F) / b) + logApproximationFactor F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logApproximationFactor F ∧
    logHouse (eval ![x, y] (shearPolynomial j G)) ≤ H + Real.log (q + 1) + q *
             (StatementData.ht ((a : F) / b) + logApproximationFactor F) ∧
    ArithmeticCore.F.logRadical (Ideal.span {eval ![x, y] (shearPolynomial j G)}) / finrank ℚ F ≤
        binaryFormRadical q G a b + logApproximationFactor F ∧
    ∀ i, logHouse ((shearPolynomial j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure IntegralGraphData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (auxiliaryPolynomialSystem r K (shearPolynomial j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (shearPolynomial j G) ≠ 0
  value_ne_zero_iff_isUnitAt2 : shearedFormValue j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, logHouse ((shearPolynomial j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : logHouse s₀ ≤ 2 * logApproximationFactor F ∧ logHouse n₀ ≤ (r ^ 4 + 1) * logApproximationFactor F ∧ logHouse M ≤ 2 * logApproximationFactor F
  value : logHouse (shearedFormValue j G z) ≤ H + Real.log (q + 1) + q * (h + logApproximationFactor F)
  point : logHouse (z (.inl 0)) ≤ h + logApproximationFactor F + Real.log (finrank ℚ F + q + 1) ∧ logHouse (z (.inl 1)) ≤
      h + logApproximationFactor F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ logNorm2 (z (.inl 0))
  unit : r * logHouse (z (.inl 2)) ≤ logHouse (shearedFormValue j G z) - logNorm2 (shearedFormValue j G z) + r * logApproximationFactor F ∧
    logHouse (z (.inl 3)) ≤ logNorm2 (shearedFormValue j G z) + 2 * r * logApproximationFactor F
  auxiliary_structure_of_components : K * logNorm2 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * logNorm2
      (shearedFormValue j G z) - N - logApproximationFactor F) ≤
    logNorm2 (z (.inl 7))
  logHouseBound2 : logHouse (z (.inl 7)) ≤ K * logHouse (z (.inl 0)) + logNorm2
      (shearedFormValue j G z) + r ^ 4 * logApproximationFactor F
  sizes : logHouse (z (.inl 4)) ≤ logHouse (z (.inl 7)) + logApproximationFactor F ∧ logHouse (z (.inl 5)) ≤
      logHouse (z (.inl 2)) + 3 * logApproximationFactor F ∧
    logHouse (z (.inl 6)) ≤ logHouse (shearedFormValue j G z) + (r ^ 4 + 1) * logApproximationFactor F ∧
    logHouse (z (.inl 8)) ≤ logHouse (z (.inl 1)) + 3 * logApproximationFactor F ∧ logHouse (z (.inl 9)) ≤
             logHouse (z (.inl 0)) + logApproximationFactor F ∧
    ∀ i, logHouse (z (.inr i)) ≤ logNorm2 (shearedFormValue j G z) + logApproximationFactor F

def IntegralGraphDataExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ StatementData.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    IntegralGraphData q r K G H (StatementData.ht ((a : F) / b)) (binaryFormRadical q G a b) j z s₀ n₀ M

def GraphBoundsOfIntegralData : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : witnessIndex r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      heightThreshold7 q r F H ≤ h →
  IntegralGraphData q r K G H h N j z s₀ n₀ M →
  FactorizationDataConditions q r K (shearPolynomial j G) h N (logNorm2 (shearedFormValue j G z)) (heightThreshold7 q r F H) z s₀ n₀ M

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open ArithmeticCore.NumberFields

theorem graph_data_of_integral_components (hE : ShearThresholdBound) (hR : IntegralGraphDataExists) (hF : GraphBoundsOfIntegralData) :
    WitnessSystemExistence := by
  intro F _ _ q r K G H a b hr hG hH hc hb hRel hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hRel ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.NumberFields

private lemma six_lt_exp_two : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_six_lt_two : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr six_lt_exp_two

private lemma log_four_lt_two : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [six_lt_exp_two])

private lemma one_le_finrank (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma logRootDiscriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma log_approximation_factor_eq (F : Type) [Field F] [NumberField F] :
    logApproximationFactor F = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [one_le_finrank F]
  unfold logApproximationFactor idealApproximationConstant
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem number_field_constant_bounds : NumberFieldConstantBounds := by
  intro F _ _
  have hd := one_le_finrank F
  have hL := logRootDiscriminant_nonneg F
  have hLogFinrankNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hProdBound : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg hLogFinrankNonneg hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold idealApproximationConstant
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
    nlinarith
  · rw [log_approximation_factor_eq]
    unfold fieldComplexity
    nlinarith [log_six_lt_two]
  · unfold fieldComplexity
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hQPos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hQPos.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_four_lt_two, mul_nonneg hLogFinrankNonneg hlq]

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace LogNormProperties

variable {F : Type} [Field F] [NumberField F]

theorem integerLogHeight_norm (x : 𝓞 F) (hx : x ≠ 0) :
    ArithmeticCore.integerLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := ArithmeticCore.F.LogHouse.one_le_abs_norm_of_ne_zero2 x hx
  unfold ArithmeticCore.integerLogHeight
  rw [max_eq_right h1]

theorem log_abs_norm_eq_degree_mul_log_norm (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * logNorm2 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm2
  rw [integerLogHeight_norm x hx, mul_div_cancel₀ _ hd.ne']

theorem logNorm_eq_log_abs_norm_div_finrank (x : 𝓞 F) (hx : x ≠ 0) :
    logNorm2 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold logNorm2
  rw [integerLogHeight_norm x hx]

end LogNormProperties

open LogNormProperties in
theorem log_norm_properties : LogNormProperties := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (ArithmeticCore.F.log_house_norm_properties F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_abs_norm_eq_degree_mul_log_norm x hx⟩
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx]
    exact div_nonneg hlo hd.le
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [logNorm_eq_log_abs_norm_div_finrank x hx, logNorm_eq_log_abs_norm_div_finrank y hy, logNorm_eq_log_abs_norm_div_finrank (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [logNorm_eq_log_abs_norm_div_finrank x hx, logNorm_eq_log_abs_norm_div_finrank (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.NumberFields

namespace ShearThresholdBound

private lemma two_add_log_le_scaled_fifth_power (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLogBound28 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end ShearThresholdBound

theorem shear_threshold_of_constant_bounds (hC : NumberFieldConstantBounds) : ShearThresholdBound := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, hLogBound28⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLogNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := ShearThresholdBound.two_add_log_le_scaled_fifth_power q r hr
  have hLogMul : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold fieldComplexity
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have hMulLe : fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) ≤
      fieldComplexity F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : fieldComplexity F * (100 * ((q : ℝ) + r) ^ 5) ≤ heightThreshold7 q r F H := by
    unfold heightThreshold7
    rw [show (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) = fieldComplexity F from rfl]
    nlinarith
  exact (hLogBound28 q).trans (hLogMul.trans (hMulLe.trans step3))

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

namespace BoundedProductRelation
variable {F : Type} [Field F] [NumberField F]

theorem place_le_house (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem house_le_of_places_le2 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logHouse_le_log_add_log {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : logHouse x ≤ Real.log C + Real.log K := by
  unfold logHouse
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (house_le_of_places_le2 _ (by positivity) h))

theorem log_mu_le_log_approximation_factor (hμ : 2 ≤ idealApproximationConstant F) : Real.log (idealApproximationConstant F) ≤ logApproximationFactor F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem place_mul2 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem place_sub_le2 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end BoundedProductRelation

open BoundedProductRelation in
theorem product_relation_of_remainder (hR : boundedIntegralRemainder) (hC : NumberFieldConstantBounds) : BoundedProductRelation := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ idealApproximationConstant F := (hC F).2.1
  have hLogBound28 := log_mu_le_log_approximation_factor hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logHouse_le_log_add_log (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((place_le_house _ w).trans (le_max_right _ _))
          (by linarith))
    have e : logHouse φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * idealApproximationConstant F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (place_le_house (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (place_le_house (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hProdBound := place_mul2 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hProdBound
      have hsub := place_sub_le2 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [place_mul2] at hsub
      have hr := hc w
      have hBetaNonneg : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have hCBetaNonneg : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hPhiNonneg : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + idealApproximationConstant F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr hBetaNonneg]
      have hCBetaLe : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + idealApproximationConstant F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have hMaxLe : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have hConstMulLe : idealApproximationConstant F * w (β : F) ≤
          idealApproximationConstant F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans hMaxLe) (by linarith)
      have hOneLeProd : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logHouse_le_log_add_log (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : logHouse β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : logHouse s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have hDefLog : logApproximationFactor F = Real.log (3 * idealApproximationConstant F) := rfl
    linarith

end ArithmeticCore.NumberFields.CoordDual.Data2

end
