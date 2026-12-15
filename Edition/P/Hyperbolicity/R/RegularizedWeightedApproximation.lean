/- Reading edition
Combines a piecewise bound on antiholomorphic derivatives with a lower Levi bound and an
approximation hypothesis to obtain holomorphic approximants with uniform regularized
weighted error estimates.
-/

import P.Hyperbolicity.L.LeviBoundsForWeightedHolomorphicNorms
import P.Hyperbolicity.P.PseudoconvexityOfComplexPolydiscs
import P.Hyperbolicity.I.IntegrabilityOfInverseSquaredNormPowers

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.RegularizedMassEstimates

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.LeviComparisonAndDbar
  ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.WeightedHolomorphicNorms

variable {n : ℕ}

def radialDbarBound (A : ℝ) (y : ComplexVec n) : ℝ := if normSq2 y < 1 / 16 then A * normSq2 y else if normSq2 y < 1 then A else 0

theorem sum_norm_sq_nonneg22 (y : ComplexVec n) : 0 ≤ normSq2 y := Finset.sum_nonneg fun i _ => by positivity

theorem norm_sq_le_sum_norm_sq3 (y : ComplexVec n) : ‖y‖ ^ 2 ≤ normSq2 y := by
  have h : ‖y‖ ≤ Real.sqrt (normSq2 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (normSq2 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = normSq2 y := Real.sq_sqrt (sum_norm_sq_nonneg22 y)

def weightedMassBound (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : ComplexVec n) 1, ENNReal.ofReal (normSq2 y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : ComplexVec n) 1))


theorem mul_rpow_le_rpow {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem regularized_mass_le_of_radial_bound {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (ComplexVec n)}
    (hOpen20 : MeasurableSet Ω) {F v : ComplexVec n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * radialDbarBound A y) :
    mass2 Ω F (fun y => v y - l / 4 * normSq2 y + ((n : ℝ) + 1 / 2) * Real.log (normSq2 y + ε ^ 2)) ≤
      weightedMassBound n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have hPoint4 : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2)))) ≤
      (ball (0 : ComplexVec n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * normSq2 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := sum_norm_sq_nonneg22 y
    have hpos : 0 < normSq2 y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * normSq2 y) * (normSq2 y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * normSq2 y) * (normSq2 y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2))) ≤
        4 / l * n * radialDbarBound A y * (Real.exp (l / 4 * normSq2 y) * (normSq2 y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : normSq2 y < 1
    · have hy1 : y ∈ ball (0 : ComplexVec n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [norm_sq_le_sum_norm_sq3 y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have hExp : Real.exp (l / 4 * normSq2 y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : normSq2 y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [radialDbarBound, h2, ↓reduceIte]
        have hm := mul_rpow_le_rpow (n := n) hN ε
        calc 4 / l * n * (A * normSq2 y) * (Real.exp (l / 4 * normSq2 y) * (normSq2 y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * normSq2 y) * (normSq2 y * (normSq2 y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * normSq2 y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * normSq2 y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [radialDbarBound, h2, h1, ↓reduceIte]
        have hSixteenLe : (normSq2 y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (normSq2 y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * normSq2 y) * (normSq2 y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ normSq2 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [radialDbarBound, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold mass2 weightedMassBound
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : ComplexVec n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * normSq2 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' hOpen20 hPoint4
    _ ≤ ∫⁻ y, (ball (0 : ComplexVec n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * normSq2 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : ComplexVec n) 1,
        (ENNReal.ofReal (c₀ * normSq2 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : ComplexVec n) 1, ENNReal.ofReal (normSq2 y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : ComplexVec n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem exists_holomorphic_regularized_bound (hL : leviFormCalculus) (hP : viscosityPshEquivalence) (hIntermediate3 : hormanderEstimateWithPshWeight) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : ComplexVec n → ℝ}
    (hWitness : ContDiffOn ℝ ∞ v (ball 0 R)) (hFormNonneg2 : ∀ y ∈ ball (0 : ComplexVec n) R, ∀ u, l * normSq2 u ≤ leviForm2 v y u)
    {g : ComplexVec n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (hGradBound : ∀ y ∈ ball (0 : ComplexVec n) R, ∀ j, ‖wirtingerDbar g y (restrictToVar j)‖ ^ 2 * Real.exp (-v y) ≤ radialDbarBound A y) :
    ∃ h : ComplexVec n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      mass2 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * normSq2 y + ((n : ℝ) + 1 / 2) * Real.log (normSq2 y + ε ^ 2)) ≤
        2 * weightedMassBound n l A := by
  set Ω : Set (ComplexVec n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : ComplexVec n → ℝ := fun y => v y + (-(l / 2)) * normSq2 y + k * Real.log (normSq2 y + ε ^ 2)
  set φ : ComplexVec n → ℝ := fun y => l / 4 * normSq2 y
  set F : ComplexVec n → ℝ := fun y => 4 / l * ∑ j, ‖wirtingerDbar g y (restrictToVar j)‖ ^ 2
  have hOmegaOpen4 : IsOpen Ω := isOpen_ball
  have hLogCard : ContDiff ℝ ∞ (fun y : ComplexVec n => Real.log (normSq2 y + ε ^ 2)) :=
    cont_diff_sum_norm_sq3.add contDiff_const |>.log fun y => by have := sum_norm_sq_nonneg22 y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (hWitness.add (contDiffOn_const.mul cont_diff_sum_norm_sq3.contDiffOn)).add (contDiffOn_const.mul hLogCard.contDiffOn)
  have hw : isPlurisubharmonic Ω w := by
    refine psh_of_smooth_levi_nonneg hP hOmegaOpen4 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (hWitness.contDiffAt (hOmegaOpen4.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : ComplexVec n => -(l / 2) * normSq2 y) y :=
      contDiffAt_const.mul (cont_diff_sum_norm_sq3.contDiffAt.of_le (by simp))
    have hLogTwo3 : ContDiffAt ℝ 2 (fun y : ComplexVec n => k * Real.log (normSq2 y + ε ^ 2)) y :=
      contDiffAt_const.mul (hLogCard.contDiffAt.of_le (by simp))
    have e1 := levi_form_add5 (f := fun y => v y + -(l / 2) * normSq2 y) (hvy.add hn2) hLogTwo3 u
    have e2 := levi_form_add5 (f := v) hvy hn2 u
    have e3 := levi_form_const_mul4 ((cont_diff_sum_norm_sq3 (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have hEstimate12 := levi_form_const_mul4 (hLogCard.contDiffAt (x := y) |>.of_le (by simp)) k u
    have hRelBound := levi_log_sq_norm_add_sq_nonneg hL hε y u
    have hSix2 := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * normSq2 y + k * Real.log (normSq2 y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * normSq2 y) + (fun y => k * Real.log (normSq2 y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * normSq2 y) = v + (fun y => -(l / 2) * normSq2 y) from rfl, e2, e3, hEstimate12, hSix2]
    have := hFormNonneg2 y hy u
    have hu := sum_norm_sq_nonneg22 u
    nlinarith [mul_nonneg hk hRelBound]
  have hD : Dominated Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul cont_diff_sum_norm_sq3.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen hOmegaOpen4 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold wirtingerDbar
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [levi_form_const_mul4 ((cont_diff_sum_norm_sq3 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (sum_norm_sq_nonneg22 u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (hOmegaOpen4.mem_nhds hy)).differentiableAt (by simp)
      rw [levi_form_const_mul4 ((cont_diff_sum_norm_sq3 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := norm_dbar_sq_le_sum_basis_sq_mul hdiff u
      calc ‖wirtingerDbar g y u‖ ^ 2 ≤ (∑ j, ‖wirtingerDbar g y (restrictToVar j)‖ ^ 2) * normSq2 u := this
        _ = F y * (l / 4 * normSq2 u) := by simp only [F]; field_simp
  obtain ⟨h, hh, hMass⟩ := hIntermediate3 n Ω g F φ w (ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.PolydiscPseudoconvexity.is_pseudoconvex_domain_ball hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have hWeightEq4 : (w + φ) = fun y => v y - l / 4 * normSq2 y + k * Real.log (normSq2 y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← hWeightEq4]
  refine hMass.trans ?_
  gcongr
  rw [hWeightEq4]
  refine regularized_mass_le_of_radial_bound hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖wirtingerDbar g y (restrictToVar j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, radialDbarBound A y := by
        gcongr with j
        exact hGradBound y hy j
    _ = 4 / l * n * radialDbarBound A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ArithmeticCore.Hyperbolic2.Subharmonic.CombinedIntermediateConditionStep.RegularizedMassEstimates
