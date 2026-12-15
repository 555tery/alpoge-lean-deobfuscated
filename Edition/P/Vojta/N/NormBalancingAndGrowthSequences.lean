/- Reading edition
Constructs a multiplier controlling logarithmic house and norm, approximates nonnegative
reals by logarithms of positive integers, and builds sequences dominating weighted partial
sums.
-/

module
public import P.Vojta.L.LogHouseBoundsForPolynomialRelations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.NormBalancing
open AuxiliaryTheory NumberField Module ArithmeticCore.V.QuotientClosure.PeriodEstimates2
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

theorem coe_ne_zero_of_ne_zero {F : Type} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by
  first
  | exact_mod_cast hx
  | simpa using hx

theorem exists_multiple_small_house_large_norm (additionLawsExistIff : HouseBoundsStatement) (hIndependent2 : IdealLogApproximation) {F : Type} [Field F] [NumberField F] (D : 𝓞 F)
    (hD : D ≠ 0) : ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ logHouse (ζ * D) ≤ logHouse D + 2 * finrank ℚ F * onePlusLogAbsDiscriminant F ∧
      finrank ℚ F * (logHouse D - 2 * finrank ℚ F * onePlusLogAbsDiscriminant F) ≤ integerLogHeight (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hdDef
  have hSumMultEqD : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hdDef, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => logHouse D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMultEqD, ← integer_log_height_norm_eq_sum_log3 additionLawsExistIff D hD]
    have := integer_log_height_norm_le additionLawsExistIff D
    linarith
  obtain ⟨ζ, -, hZetaNeZero, hζ⟩ := hIndependent2 F ⊤ top_ne_bot t hsum
  have hLD : 1 ≤ onePlusLogAbsDiscriminant F := (additionLawsExistIff F).1
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := coe_ne_zero_of_ne_zero hD
  have hζ' : (ζ : F) ≠ 0 := coe_ne_zero_of_ne_zero hZetaNeZero
  have hlog : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F, logHouse D - 2 * d * onePlusLogAbsDiscriminant F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ logHouse D + 2 * d * onePlusLogAbsDiscriminant F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [hlog]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have hZetaMulDNeZero : ζ * D ≠ 0 := mul_ne_zero hZetaNeZero hD
  refine ⟨ζ, hZetaNeZero, ?_, ?_⟩
  · have hL : 0 ≤ logHouse D + 2 * d * onePlusLogAbsDiscriminant F := by
      have := logHouse_nonneg2 additionLawsExistIff D
      positivity
    refine (log_house_le_iff_infinite_place_le_exp additionLawsExistIff _ _ hL).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (coe_ne_zero_of_ne_zero hZetaMulDNeZero)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [integer_log_height_norm_eq_sum_log3 additionLawsExistIff _ hZetaMulDNeZero]
    calc d * (logHouse D - 2 * d * onePlusLogAbsDiscriminant F) = ∑ w : InfinitePlace F, (w.mult : ℝ) * (logHouse D - 2 * d * onePlusLogAbsDiscriminant F) := by
          rw [← Finset.sum_mul, hSumMultEqD]
      _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_between2 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

theorem exists_nat_seq_dominating_partial_sums (A W r : ℝ) (d : ℕ) (hA : 0 ≤ A) (hW : 0 ≤ W) (hr : 0 < r) :
    ∃ G : ℕ → ℕ, ∀ j, A + W * d * ∑ i ∈ Finset.range j, (G i : ℝ) ≤ r / 4 * G j := by
  set B : ℕ := ⌈4 * A / r⌉₊
  set Q : ℕ := ⌈1 + 4 * W * d / r⌉₊
  refine ⟨fun j => B * Q ^ j, fun j => ?_⟩
  have hB : 4 * A / r ≤ B := Nat.le_ceil _
  have hQ : 1 + 4 * W * d / r ≤ Q := Nat.le_ceil _
  have hB' : A ≤ r / 4 * B := by
    rw [div_le_iff₀ hr] at hB
    linarith
  have hQ' : W * d ≤ r / 4 * ((Q : ℝ) - 1) := by
    have : 4 * W * d / r ≤ (Q : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hr] at this
    linarith
  have hGeomSum : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have hLogBoundNonneg2 : (0 : ℝ) ≤ B := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        gcongr
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, hGeomSum]
        ring

end ArithmeticCore.V.QuotientClosure.NormBalancing
