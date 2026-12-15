/- Reading edition
Establishes smoothness and scaling of squared norms, additivity of Levi forms, a Wirtinger
chain rule, and continuity of squared norms of both Wirtinger derivative arrays.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AuxiliaryConsequenceStep.WirtingerDerivativeNormContinuity

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

theorem sum_norm_sq_nonneg24 (v : ComplexVec n) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem sq_norm_real_mul (c : ℝ) (w : ComplexVec n) : normSq2 (fun j => (c : ℂ) * w j) = c ^ 2 * normSq2 w := by
  unfold normSq2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem cont_diff_sum_norm_sq5 : ContDiff ℝ ∞ (normSq2 : ComplexVec n → ℝ) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem levi_form_add6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    leviForm2 (fun z => f z + g z) y v = leviForm2 f y v + leviForm2 g y v := by
  have hRealization : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hzSpec3
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (hzSpec3.differentiableAt (by norm_num))
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold leviForm2
  have hs : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf1.hasFDerivAt.add hg1.hasFDerivAt).fderiv
  rw [hRealization.fderiv_eq, hs]
  simp only [add_apply]
  ring

theorem wirtinger_dz_real_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℝ} {χ : ℝ → ℝ}
    {y : E} {c : ℝ} (hf : DifferentiableAt ℝ f y) (hχ : HasDerivAt χ c (f y)) (v : E) :
    exists_conjugating (fun z => (χ (f z) : ℂ)) y v = c * exists_conjugating (fun z => (f z : ℂ)) y v := by
  have h1 : fderiv ℝ (fun z => (χ (f z) : ℂ)) y = ofRealCLM.comp (c • fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hχ.comp_hasFDerivAt y hf.hasFDerivAt)).fderiv
  have h2 : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).fderiv
  unfold exists_conjugating
  rw [h1, h2]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, ofRealCLM_apply,
    ofReal_mul]
  ring

theorem continuousOn_wirtinger_sq_norms {Ω : Set (ComplexVec n)} (hOpen27 : IsOpen Ω) {f : ComplexVec n → ℂ}
    (hf : ContDiffOn ℝ ∞ f Ω) :
    ContinuousOn (fun y => normSq2 fun j => exists_conjugating f y (restrictToVar j)) Ω ∧
      ContinuousOn (fun y => normSq2 fun j => wirtingerDbar f y (restrictToVar j)) Ω := by
  have hd : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen hOpen27 (by simp)
  have hWitness : ∀ w : ComplexVec n, ContinuousOn (fun y => fderiv ℝ f y w) Ω := fun w =>
    hd.clm_apply continuousOn_const
  unfold normSq2 exists_conjugating wirtingerDbar
  constructor
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((hWitness _).sub (continuousOn_const.mul (hWitness _))).div_const 2).norm).pow 2
  · exact continuousOn_finsetSum _ fun j _ =>
      ((((hWitness _).add (continuousOn_const.mul (hWitness _))).div_const 2).norm).pow 2

end ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.AuxiliaryConsequenceStep.WirtingerDerivativeNormContinuity
