/- Reading edition
Combines local estimates, truncated counting and pair minor bounds to show points are
exceptional or the height of polynomial values is bounded by a weighted combination of
coordinate heights.
-/

import P.Arithmetic.M.MinorBoundQuotientStatements
import P.Vojta.S.SpecialisedPolynomialHeightBounds

noncomputable section
namespace ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields
open ArithmeticCore.V.importedCharts (HeightBoundFromLocalEstimates TruncatedCountProperties PeriodRepresentation)

private theorem normalized_height_le_of_sum_bound2 {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hFSBound : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have hdPos : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have hLogLeR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left hLogLeR (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT hdPos.le
  rw [div_le_iff₀ hdPos]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem exceptional_or_period_height_bound (hsum : HeightBoundFromLocalEstimates) (hHeightBound45 : TruncatedCountProperties) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (hLift39 : specializationPointLifting a G) (hBC : periodLogJacobianReduction G) (hPeriodLog : ExplicitPairHeightBound E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : PeriodRepresentation P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (hHeight17 : IsAdmissiblePair2 P T) (hNotMem31 : PairBounded2 g P T)
    (h𝒞 : PeriodRepresentationSized g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : Specialises2 P.x y) (ha : P.M + 1 ≤ a) (hGLeG : g ≤ G g) (hGLe17 : G (G g) ≤ C)
    (hLeC3 : E g ≤ C) (hDefaultNonneg : 0 ≤ parameterBound4 C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * parameterBound4 (E g) F + (m + 2) * R ≤ parameterBound4 C F) :
    Exceptional2 C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + parameterBound4 C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hHeightBound := hHeightBound45 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have hEvalZero : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [hEvalZero, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) hHeightBound.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases hLift39 (G g) P T ha (ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.pair_bounded_mono hGLeG hNotMem31) F y hy with hex | ⟨z, hSpec57, hzx⟩
  · exact .inl (ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.exceptional_mono hGLe17 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, hSqBound, hQAux, hR, hu, hBound, hb⟩ := hBC g P T m k N f 𝒞 hf hNotMem31 hHeight17 h𝒞
  rcases hPeriodLog g P T (Fin n) u hNotMem31 hHeight17 (by simpa using hn) hu hBound F z hSpec57 with hex | hfr
  · refine .inl (ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.exceptional_mono hLeC3 ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, hJ, huZ, hg, hPoleSupp, hLoc, hloc⟩ := hb F z hSpec57
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => hSpec57 _ (hQAux i)
  have hValEval : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.aeval_mem_and_val_aeval25 z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have hCrossEq : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.mem_and_val_mul z (hValEval i).1 (hfA j),
      ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.mem_and_val_mul z (hValEval j).1 (hfA i), (hValEval i).2, (hValEval j).2] at this
  have hpf := ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedPolynomialHeightBound.log_height_le_of_cross_mul_eq hy0 hCrossEq
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hSumApplied := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.logJacobian2 (u a))) (fun a i => z.val (u a i)) (importedCharts.IsBadFinitePlace P y) hPoleSupp hLoc
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) hJ huZ (hHeightBound.2.2 hg) hloc
  have hSumEq : ∑ l : Fin m, placeLogSum (fun β => z.val (P.logJacobian2 (u β)))
      (fun β i => z.val (u β i)) (hPoleSupp l) (hLoc l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * parameterBound4 (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * parameterBound4 (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (hPoleSupp l) (hLoc l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hHeightBound.1]
  exact normalized_height_le_of_sum_bound2 hd hh hR hm (hpf.trans hSumApplied) hSumEq (hC R hSqBound)

end ArithmeticCore.PointBounds2.SpecialisedTowerEstimates
