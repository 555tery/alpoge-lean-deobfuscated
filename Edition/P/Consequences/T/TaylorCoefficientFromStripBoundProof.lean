/- Reading edition
Combines analyticity, lattice avoidance and Cauchy estimates to bound Taylor coefficients
along direction (1,a) by rewriting the line through half periods as shifted half period
points.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open StatementData

namespace TaylorCoefficientBoundAssembly

private theorem first_period_ne_zero4 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem omega_two_ne_zero2 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem halfPeriod_line_eq_shiftedPoint (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      shiftedHalfPeriodPoint Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := first_period_ne_zero4 Λ
  have h₂ := omega_two_ne_zero2 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [shiftedHalfPeriodPoint] <;> field_simp

private theorem scaled_norms_le_radius (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (hReductionBound : IsReducedPeriodPair Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero4 Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := hReductionBound.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end TaylorCoefficientBoundAssembly

open TaylorCoefficientBoundAssembly in
theorem taylor_coefficient_bound_assembly : TaylorCoefficientBoundAssembly := by
  intro hAn hOpenInter hCSpec p _ Λ c S S' Φ a k n r R E σ hp hReductionBound hn hR hσ hrn hrFourth hpAux3 hS
      hΦ auxiliaryBlockCompatibility
  set F : ℂ → ℂ := fun ζ => weightedWeierstrassPProductSum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have hUpper : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine scaled_norms_le_radius Λ p a r ζ hReductionBound (le_trans ?_ hpAux3)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := hUpper ζ hζ
    have hUpperEstimate : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + torsionLift Λ b ∉
          Λ.lattice := by
      intro i b
      rw [halfPeriod_line_eq_shiftedPoint Λ p]
      fin_cases i
      · simpa [shiftedHalfPeriodPoint] using hOpenInter p Λ 0 _ b hp hReductionBound (ht.trans hrFourth)
      · simpa [shiftedHalfPeriodPoint] using hOpenInter p Λ 1 _ b hp hReductionBound (hu.trans hrFourth)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ hUpperEstimate).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := hUpper ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have htSpec : t + s = p * a * ζ / Λ.ω₂ := by ring
    have hStepError : ‖t‖ ≤ r := ht
    have hNormAddLe : ‖t + s‖ ≤ r := by rw [htSpec]; exact hu
    have hMapAux4 : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (hStepError.trans hrn)
    have hVal2 : Φ t s = S t * S' (t + s) * F ζ := by
      rw [auxiliaryBlockCompatibility t s (hStepError.trans hrFourth) (hNormAddLe.trans hrFourth), hF]
      simp only
      rw [halfPeriod_line_eq_shiftedPoint Λ p]
    have hE := hΦ t s hMapAux4 hs
    obtain ⟨hS₁, -⟩ := hS t hStepError
    obtain ⟨-, hS₂⟩ := hS (t + s) hNormAddLe
    rw [hVal2, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := hCSpec F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
