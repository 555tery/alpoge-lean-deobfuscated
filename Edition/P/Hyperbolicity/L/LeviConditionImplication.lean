/- Reading edition
Derives a Levi type positivity conclusion on an open set from a weaker hypothesis,
splitting on whether the tangent direction vanishes, under assumed predicates whose exact
meaning is defined elsewhere.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.C.CircleMajorantApprox
import P.Hyperbolicity.R.RealPolynomialApproximationOnCircle
import P.Hyperbolicity.P.PlurisubharmonicImpliesViscosity
import P.Hyperbolicity.V.ViscosityPshPolynomialDiskBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open ArithmeticCore.Hyperbolic2.CircleMajorantApprox ArithmeticCore.Hyperbolic2.CirclePolynomialApproximation
  ArithmeticCore.Hyperbolic2.PshImpliesViscosityPsh ArithmeticCore.Hyperbolic2.ViscosityPolynomialDiskBound

namespace ArithmeticCore.Hyperbolic2

theorem levi_condition_implication : BaseToBaseConsequence := by
  intro hL n Ω w hOmegaPos hw
  refine ⟨fun ht => ⟨hw, fun y v hD => ?_⟩, isViscosityPsh_of_isPsh hOmegaPos⟩
  rcases eq_or_ne v 0 with rfl | hWitness
  · simp [Real.circleAverage_const]
  have hS : ∀ ζ ∈ sphere (0 : ℂ) 1, y + ζ • v ∈ Ω := fun ζ hζ =>
    hD ζ (sphere_subset_closedBall hζ)
  have hcont : Continuous fun ζ : ℂ => y + ζ • v := by fun_prop
  have hUSC : UpperSemicontinuousOn (fun ζ : ℂ => w (y + ζ • v)) (sphere 0 1) :=
    hw.1.comp (g := fun ζ : ℂ => y + ζ • v) hcont.continuousOn hS
  have hb : ∃ b, ∀ ζ ∈ sphere (0 : ℂ) 1, b ≤ w (y + ζ • v) := by
    have key : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ b, ∀ᶠ ζ' in 𝓝 ζ, b ≤ w (y + ζ' • v) := by
      intro ζ hζ
      obtain ⟨b, hb⟩ := hw.2 _ (hS ζ hζ)
      exact ⟨b, hcont.continuousAt.eventually hb⟩
    choose! B hB using key
    obtain ⟨t, htS, hcov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover
      (fun ζ => {ζ' | B ζ ≤ w (y + ζ' • v)}) (fun ζ hζ => hB ζ hζ)
    refine ⟨-∑ ζ ∈ t, |B ζ|, fun ζ hζ => ?_⟩
    obtain ⟨zetaZero, hZetaZeroMem, hZetaZero⟩ := mem_iUnion₂.1 (hcov hζ)
    have hsum : |B zetaZero| ≤ ∑ ζ ∈ t, |B ζ| :=
      Finset.single_le_sum (f := fun ζ => |B ζ|) (fun _ _ => abs_nonneg _) hZetaZeroMem
    have hle : B zetaZero ≤ w (y + ζ • v) := hZetaZero
    linarith [neg_abs_le (B zetaZero)]
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨h, hh, hgh, hCircleAverage⟩ := exists_continuous_majorant_circleAverage hUSC hb (δ := δ / 4) (by positivity)
  obtain ⟨P, hP⟩ := exists_polynomial_re_approx_on_circle (h := fun ζ => h ζ + δ / 4) (hh.add continuous_const)
    (δ := δ / 4) (by positivity)
  have hle : w y ≤ (P.eval 0).re := viscosity_psh_le_polynomial_on_disk hL hOmegaPos hw ht hWitness hD P fun ζ hζ => by
    have h1 := hP ζ hζ
    have h2 := hgh ζ hζ
    rw [abs_lt] at h1
    linarith [h1.1]
  have hPc : Continuous fun ζ => (P.eval ζ).re := Complex.continuous_re.comp P.continuous
  have hmono : Real.circleAverage (fun ζ => (P.eval ζ).re) 0 1 ≤
      Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 := by
    apply Real.circleAverage_mono hPc.continuousOn.circleIntegrable'
      (hh.add continuous_const).continuousOn.circleIntegrable'
    intro ζ hζ
    have h1 := hP ζ (by simpa using hζ)
    rw [abs_lt] at h1
    show (P.eval ζ).re ≤ h ζ + δ / 2
    linarith [h1.2]
  rw [circleAverage_polynomial_re] at hmono
  have hAdd2 : Real.circleAverage (fun ζ => h ζ + δ / 2) 0 1 = Real.circleAverage h 0 1 + δ / 2 := by
    rw [Real.circleAverage_fun_add hh.continuousOn.circleIntegrable'
      continuous_const.continuousOn.circleIntegrable', Real.circleAverage_const]
  linarith

end ArithmeticCore.Hyperbolic2
