/- Reading edition
Writes x-coordinates as scaled coprime integer vectors, bounds gcd losses by the
discriminant, and shows doubling changes naive height by four times up to a
coefficient-height error, bounding canonical minus naive height.
-/

module

public import P.Consequences.H.HeightLowerBoundRoadmap
public import Mathlib.NumberTheory.Height.NumberField

public section

namespace ArithmeticResults

open Real Filter Topology Height WeierstrassCurve WeierstrassCurve.Affine

private lemma duplication_map_smul (A B : ℤ) (t : ℚ) (v : Fin 2 → ℚ) :
    duplicationForms A B (t • v) = t ^ 4 • duplicationForms A B v := by
  ext i; fin_cases i <;> simp [duplicationForms] <;> ring

private lemma duplication_map_int_cast {R : Type} [CommRing R] (A B : ℤ) (u : Fin 2 → ℤ) :
    duplicationForms A B (fun i ↦ (u i : R)) = fun i ↦ ((duplicationForms A B u i : ℤ) : R) := by
  ext i; fin_cases i <;> simp [duplicationForms]

private lemma iSup_abs_eq_norm (w : Fin 2 → ℤ) :
    (((⨆ i, |w i|) : ℤ) : ℝ) = ‖fun i ↦ (w i : ℝ)‖ := by
  have h1 : (⨆ i, |w i|) = max |w 0| |w 1| := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp
    · exact Finite.le_ciSup_of_le 0 le_rfl
    · exact Finite.le_ciSup_of_le 1 le_rfl
  have h2 : ‖fun i ↦ (w i : ℝ)‖ = max |(w 0 : ℝ)| |(w 1 : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_) (max_le ?_ ?_)
    · fin_cases i <;> simp [Real.norm_eq_abs]
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (w i : ℝ)) 1
  rw [h1, h2]
  push_cast
  rfl

private lemma logHeight_int_vector (u : Fin 2 → ℤ) (hu : Int.gcd (u 0) (u 1) ≠ 0) :
    logHeight (fun i ↦ (u i : ℚ)) =
      Real.log ‖fun i ↦ (u i : ℝ)‖ - Real.log (Int.gcd (u 0) (u 1)) := by
  set g := Int.gcd (u 0) (u 1)
  have hgPos : 0 < g := Nat.pos_of_ne_zero hu
  set w : Fin 2 → ℤ := fun i ↦ u i / g
  have huw : ∀ i, u i = g * w i := by
    intro i; fin_cases i
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    · exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
  have hw1 : Int.gcd (w 0) (w 1) = 1 := Int.gcd_div_gcd_div_gcd hgPos
  have hGcdOne : Finset.univ.gcd w = 1 := by
    have : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    simp only [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [(normalize_associated (w 1)).gcd_eq_right (w 0), ← Int.coe_gcd, hw1, Nat.cast_one]
  have hWNeZero2 : (fun i ↦ (w i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hw1
    simp at hw1
  have hq : (fun i ↦ (u i : ℚ)) = (g : ℚ) • fun i ↦ (w i : ℚ) := by
    ext i; simp [huw i]
  have hr : (fun i ↦ (u i : ℝ)) = (g : ℝ) • fun i ↦ (w i : ℝ) := by
    ext i; simp [huw i]
  have hg0 : (g : ℚ) ≠ 0 := by positivity
  rw [hq, logHeight_smul_eq_logHeight _ hg0,
    show (fun i ↦ (w i : ℚ)) = ((↑) : ℤ → ℚ) ∘ w from rfl,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hGcdOne, iSup_abs_eq_norm, hr, norm_smul,
    Real.norm_natCast, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hWNeZero2)]
  ring

private lemma exists_coprime_xRep {A B : ℤ} (P : ShortCurvePoint A B) :
    ∃ (u : Fin 2 → ℤ) (t : ℚ), t ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧
      P.xRep = t • fun i ↦ (u i : ℚ) := by
  cases P with
  | zero =>
    refine ⟨![1, 0], 1, one_ne_zero, by simpa using isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [Point.xRep]
  | some x y h =>
    refine ⟨![x.num, x.den], (x.den : ℚ)⁻¹, by simp [x.den_nz], ?_, ?_⟩
    · simpa using Rat.isCoprime_num_den x
    · ext i; fin_cases i
      · simp [Point.xRep, inv_mul_eq_div, Rat.num_div_den]
      · simp [Point.xRep, x.den_nz]

private lemma log_divisor_disc_le {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0) {g : ℕ}
    (hg : (g : ℤ) ∣ 4 * shortDiscriminantFactor A B) :
    0 ≤ Real.log g ∧ Real.log g ≤ 8 * shortCurveHeight A B := by
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have hM2 : 2 ≤ M := le_max_right _ _
  have hMAux8 : |(A : ℝ) ^ 3| ≤ M := by
    rw [abs_pow]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hCardLeM : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hIndexJ : shortCurveHeight A B = Real.log M := rfl
  have hLogTwo : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM2
  have hLogTwoPow2 : Real.log ((2 : ℝ) ^ 7) = 7 * Real.log 2 := by
    rw [Real.log_pow]; norm_num
  have hLogOneTwentyFour : Real.log 124 ≤ 7 * Real.log 2 := by
    rw [← hLogTwoPow2]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hPowLe16 : 4 * shortDiscriminantFactor A B ≠ 0 := mul_ne_zero (by norm_num) hD
  have hPointwiseLe : g ≤ (4 * shortDiscriminantFactor A B).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hPowLe16) (Int.ofNat_dvd_left.mp hg)
  have hgAux : (g : ℝ) ≤ |((4 * shortDiscriminantFactor A B : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hPointwiseLe
  have hDAux8 : |((4 * shortDiscriminantFactor A B : ℤ) : ℝ)| ≤ 124 * M := by
    have h3 := abs_le.mp hMAux8
    have hB0 : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le]
    simp only [shortDiscriminantFactor]
    push_cast
    constructor <;> nlinarith
  refine ⟨Real.log_natCast_nonneg g, ?_⟩
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, hIndexJ]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have hle : Real.log g ≤ Real.log (124 * M) :=
      Real.log_le_log (by exact_mod_cast hpos) (hgAux.trans hDAux8)
    rw [Real.log_mul (by norm_num) (by linarith)] at hle
    rw [hIndexJ]
    linarith

private lemma duplication_height_diff_le (hF : DuplicationXRepFormula) (hFoundation3 : DuplicationGcdDivisibility) {C₀ : ℝ}
    (hC₀ : ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ v : Fin 2 → ℝ, v ≠ 0 →
      |Real.log ‖duplicationForms A B v‖ - 4 * Real.log ‖v‖| ≤ C₀ * shortCurveHeight A B)
    {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0) (P : ShortCurvePoint A B) :
    |(2 • P).naiveHeight - 4 * P.naiveHeight| ≤ (C₀ + 8) * shortCurveHeight A B := by
  obtain ⟨u, t, ht, hcop, hP⟩ := exists_coprime_xRep P
  obtain ⟨s, hs, hFixTwoP⟩ := hF A B hD P
  have hg1 : Int.gcd (u 0) (u 1) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hu : Int.gcd (u 0) (u 1) ≠ 0 := by omega
  have hgd : (Int.gcd (duplicationForms A B u 0) (duplicationForms A B u 1) : ℤ) ∣ 4 * shortDiscriminantFactor A B := by
    have h := hFoundation3 A B hD (u 0) (u 1) hcop
    have hu2 : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
    rwa [hu2] at h
  have hg0 : Int.gcd (duplicationForms A B u 0) (duplicationForms A B u 1) ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_dvd_iff] at hgd
    exact mul_ne_zero (by norm_num) hD hgd
  have hP' : P.naiveHeight = Real.log ‖fun i ↦ (u i : ℝ)‖ := by
    rw [Point.naiveHeight_eq_logHeight, hP, logHeight_smul_eq_logHeight _ ht,
      logHeight_int_vector u hu, hg1, Nat.cast_one, Real.log_one, sub_zero]
  have hFixTwoPPrime : (2 • P).naiveHeight = Real.log ‖duplicationForms A B (fun i ↦ (u i : ℝ))‖ -
      Real.log (Int.gcd (duplicationForms A B u 0) (duplicationForms A B u 1)) := by
    rw [Point.naiveHeight_eq_logHeight, hFixTwoP, logHeight_smul_eq_logHeight _ hs, hP, duplication_map_smul,
      logHeight_smul_eq_logHeight _ (pow_ne_zero 4 ht), duplication_map_int_cast,
      logHeight_int_vector _ hg0, duplication_map_int_cast]
  have hWitness : (fun i ↦ (u i : ℝ)) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.zero_apply, Int.cast_eq_zero] at h0 h1
    rw [h0, h1] at hg1
    simp at hg1
  have hlog := abs_le.mp (hC₀ A B hD _ hWitness)
  obtain ⟨hLowerBound, hlLarge⟩ := log_divisor_disc_le hD hgd
  rw [hFixTwoPPrime, hP', abs_le, add_mul]
  constructor <;> linarith

theorem canonical_naive_height_diff_bound : CanonicalNaiveComparisonStep := by
  intro hRank hF hFoundation3 hNormAux4 A B hD P
  set K := ((duplicationConstant : ℝ) + 8) * shortCurveHeight A B with hK
  have hStep17 : ∀ Q : ShortCurvePoint A B, |(2 • Q).naiveHeight - 4 * Q.naiveHeight| ≤ K :=
    fun Q ↦ duplication_height_diff_le hF hFoundation3 hNormAux4 hD Q
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hStep17 0)
  have hb : ∀ m : ℕ, |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| ≤
      K / 3 * (1 - 1 / 4 ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hOff2 : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [pow_succ', mul_smul]
      have h4 : (0 : ℝ) < 4 ^ m := by positivity
      have hdiff : ((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
          ((2 ^ m) • P).naiveHeight / 4 ^ m =
          ((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
            4 ^ (m + 1) := by
        rw [hOff2]; field_simp; ring
      have hq : |((2 • ((2 ^ m) • P)).naiveHeight - 4 * ((2 ^ m) • P).naiveHeight) /
          4 ^ (m + 1)| ≤ K / 4 ^ (m + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ (m + 1))]
        exact div_le_div_of_nonneg_right (hStep17 _) (by positivity)
      calc |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) - P.naiveHeight|
          ≤ |((2 ^ (m + 1)) • P).naiveHeight / 4 ^ (m + 1) -
              ((2 ^ m) • P).naiveHeight / 4 ^ m| +
            |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight| := abs_sub_le _ _ _
        _ ≤ K / 4 ^ (m + 1) + K / 3 * (1 - 1 / 4 ^ m) := by rw [hdiff]; exact add_le_add hq ih
        _ = K / 3 * (1 - 1 / 4 ^ (m + 1)) := by rw [pow_succ]; field_simp; ring
  have ht : Tendsto (fun m : ℕ ↦ |((2 ^ m) • P).naiveHeight / 4 ^ m - P.naiveHeight|) atTop
      (𝓝 |canonicalHeight4 P - P.naiveHeight|) := ((hRank A B hD P).sub_const _).abs
  have hfin : |canonicalHeight4 P - P.naiveHeight| ≤ K / 3 :=
    le_of_tendsto' ht fun m ↦
      (hb m).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))
  have hPowLe2 : (duplicationConstant : ℝ) = 15 := by norm_num [duplicationConstant]
  have hAuxBound : (heightDiffConstant : ℝ) = 8 := by norm_num [heightDiffConstant]
  rw [hK, hPowLe2] at hfin hK0
  rw [hAuxBound]
  have hIndexJ : 0 ≤ shortCurveHeight A B := by linarith
  linarith

end ArithmeticResults
