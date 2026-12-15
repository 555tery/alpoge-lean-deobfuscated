/- Reading edition
Transfers a counting statement from a growth function to its lifted growth function, first
establishing that the relevant height parameter is at least one before assembling the
bound.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
import P.Consequences.D.DistinctThueSolutionCoordinates
import P.Consequences.T.ThueGradientErrorLowerBound
import P.Consequences.T.ThueDataHeightSum
import P.Consequences.G.GrowthFunctionIterateEstimates
import P.Consequences.L.LogarithmicInequalityManipulations

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2

theorem lift_bound_transfer : LiftedSmallThueSolutionBound := by
  intro G G' hGG' pderiv_subst2 fib n hn r φ H m T hφ hH hm hT hcard
  have hOneLeH : 1 ≤ H := by
    obtain ⟨j, hj⟩ : ∃ j, φ.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      have : φ = 0 := Polynomial.ext fun j => by simp [h j]
      exact not_squarefree_zero (R := ℚ[X]) (by simpa [this] using hφ.1)
    have := hH j
    have : (1 : ℤ) ≤ |φ.coeff j| := Int.one_le_abs hj
    omega
  obtain ⟨hb1, hb2, hb3⟩ := growth_iterate_bounds hGG'.1 hn r
  have hG' := hGG'.2 (n + r)
  set good := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ homogeneousEval (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}
    with hGood
  have hEncardGt : (G (2 * n + r + 6) : ℕ∞) < (Prod.fst '' good).encard :=
    many_distinct_regular_thue_firsts hn hφ hT (lt_of_le_of_lt (by exact_mod_cast hb1.trans hG') hcard)
  obtain ⟨q, ⟨p, ⟨hpT, hx, hy, hImageY⟩, rfl⟩, hQSpec⟩ := fib (2 * n + r + 6) (Fin (n + 1) ⊕ Fin 2) Unit (Fin 3)
    (homogeneousSystemPolys n) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun i => ⟨(homogeneousSystemPolys_bounded n i).1.trans (by omega),
      (homogeneousSystemPolys_bounded n i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩) ℚ trivial
    (homogeneousParamValues n φ m) ((fun p : ℤ × ℤ => (homogeneousPointValues p.1 p.2, homogeneousDerivationValues n φ p.1 p.2)) '' good)
    (by
      rintro _ ⟨p, ⟨hpT, -, -, hΦ⟩, rfl⟩
      exact homogeneous_system_holds (by omega) (hT p hpT).1 hΦ)
    (by
      intro P hP hExistsEval
      obtain ⟨_, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, hPairNe⟩ := exists_nonzero_eval_of_degree_lt_card
        (S := (Int.cast : ℤ → ℚ) '' (Prod.fst '' good)) (by rwa [Int.cast_injective.encard_image]) hP hExistsEval
      exact ⟨_, ⟨p, hp, rfl⟩, hPairNe⟩)
  dsimp only at hQSpec
  obtain ⟨R, hRBound, hRProp, hRSpec11⟩ := pderiv_subst2 n hn φ H hφ hH
  set A : ℕ := G n with hA
  have hA1 : 1 ≤ A := (Nat.one_le_pow _ _ (by omega)).trans (hGG'.1.2 n)
  have hBound := thue_error_ge_log_coordinate_bound (by omega) hm hx hy (hT p hpT).1 hImageY hRBound
    ((hRSpec11 p.1 p.2).1 (hT p hpT).2) (B := (A : ℝ) * (H : ℝ) ^ A)
    (by exact_mod_cast (hRSpec11 p.1 p.2).2) hQSpec
  have hBoundAux := thue_data_log_height_sum_le (n := n) (x := p.1) (by omega) hOneLeH hH hm hy
  rw [Module.finrank_self, Rat.numberField_discr, show 2 * n + r + 6 + 1 = 2 * n + r + 7 by omega] at hBound
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at hBound
  set M : ℝ := max |(p.1 : ℝ)| |(p.2 : ℝ)| with hM
  have hM1 : 1 ≤ M := le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
  set L := Real.log M with hL
  have hLNonneg : 0 ≤ L := Real.log_nonneg hM1
  have hHPos : (0 : ℝ) < H := by exact_mod_cast hOneLeH
  have hAPos : (0 : ℝ) < A := by exact_mod_cast hA1
  have hLogAH : Real.log ((A : ℝ) * (H : ℝ) ^ A) = Real.log A + A * Real.log H := by
    rw [Real.log_mul hAPos.ne' (pow_ne_zero _ hHPos.ne'), Real.log_pow]
  have hLogRLe : Real.log |(R : ℝ)| ≤ Real.log A + A * Real.log H := by
    rw [← hLogAH]
    exact Real.log_le_log (by exact_mod_cast abs_pos.2 hRBound) (by exact_mod_cast hRProp)
  have hLogTwoM : Real.log (2 * M) = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
  set K : ℝ := (G (2 * n + r + 7) : ℝ) with hK
  set k : ℝ := 2 * n + r + 7 with hk
  have hKPos : 0 < k := by positivity
  have hk' : ((2 * n + r + 6 : ℕ) : ℝ) + 1 = k := by push_cast; ring
  rw [hk'] at hBound
  have hn2 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (r : ℝ) * L ≤ (2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K) + Real.log |(m : ℝ)| +
      (2 * k * A + n + 1) * Real.log H := by
    have h1 : ((n : ℝ) - 2) * L - 2 * (Real.log A + A * Real.log H) ≤ 1 / k * (((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L)) + K := by
      have e := mul_le_mul_of_nonneg_left hBoundAux (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [hLogTwoM] at e
      linarith
    have h2 : k * (((n : ℝ) - 2) * L) - 2 * k * (Real.log A + A * Real.log H) ≤ ((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L) + k * K := by
      have e := mul_le_mul_of_nonneg_left h1 hKPos.le
      have e' : k * (1 / k * (((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L)) + K) = ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L) + k * K := by
        field_simp
      rw [e'] at e
      linarith
    have h3 : (r : ℝ) * L + 4 * L ≤ k * (((n : ℝ) - 2) * L) := by
      have e : (r : ℝ) + 4 ≤ k * ((n : ℝ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e hLNonneg]
    nlinarith
  have ha : (1 : ℤ) ≤ max |p.1| |p.2| := le_max_of_le_right (Int.one_le_abs hy)
  refine ⟨p, hpT, pow_le_of_log_bound ha hm hOneLeH (γ := 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K)
    (β := 2 * k * A + n + 1) ?_ ?_ ?_⟩
  · have e : 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K = ((2 * (2 * n + r + 7) : ℕ) : ℝ) *
        Real.log A + Real.log n + ((4 : ℕ) : ℝ) * Real.log 2 + (((2 * n + r + 7) * G (2 * n + r + 7) : ℕ) : ℝ) * 1 := by
      rw [hk, hK]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hAPos, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_log two_pos]
    have hExpLeThree : Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ (3 : ℝ) ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have hCastLe : ((A ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) : ℕ) : ℝ) ≤
        G' (n + r) := by exact_mod_cast hb2.trans hG'
    have hBoundLe : (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤
        (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      mul_le_mul_of_nonneg_left hExpLeThree (by positivity)
    push_cast at hCastLe
    norm_num at hCastLe hBoundLe ⊢
    linarith
  · have e : ((2 * (2 * n + r + 7) * A + n + 1 : ℕ) : ℝ) ≤ G' (n + r) := by exact_mod_cast hb3.trans hG'
    rw [hk]
    push_cast at e
    linarith
  · have e : Real.log ((max |p.1| |p.2| : ℤ) : ℝ) = L := by
      rw [hL, hM]
      push_cast
      rfl
    rw [e]
    linarith

end ArithmeticResults.Integral
