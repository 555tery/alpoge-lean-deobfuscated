/- Reading edition
Controls changes in the Gram pairing under perturbations of both arguments and uses
vanishing error bounds to derive the frame Gram law from transport.
-/

import P.NumberFields.F.FrameTransportConsequencesPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace FrameGramOfTransport

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_one (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α l).coeff 0) = fun α =>
      Pi.single α (1 : PrimeCoordinates.PrimeFieldClosure p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame2
  rw [key]
  convert (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem nonpos_of_small_error_bound {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem abs_gram_sub_le_of_dist_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y x' y' :
    X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |pairing2 x y - pairing2 x' y'| ≤ norm2 x * ε + (norm2 y + ε) * ε := by
  have first : |pairing2 x y - pairing2 x y'| ≤ norm2 x * ε :=
    (abs_inner_sub_le_norm_mul_dist x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (normOf_nonneg x))
  have hny : norm2 y' ≤ norm2 y + ε := by
    have := dist_triangle y' y 0
    simp only [MetricCone.norm2] at *
    linarith
  have second : |pairing2 x y' - pairing2 x' y'| ≤ (norm2 y + ε) * ε := by
    rw [inner_comm x y', inner_comm x' y']
    exact (abs_inner_sub_le_norm_mul_dist y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((normOf_nonneg y').trans hny))
  calc |pairing2 x y - pairing2 x' y'| = |(pairing2 x y - pairing2 x y') + (pairing2 x y' - pairing2 x' y')| := by ring_nf
    _ ≤ |pairing2 x y - pairing2 x y'| + |pairing2 x y' - pairing2 x' y'| := abs_add_le _ _
    _ ≤ norm2 x * ε + (norm2 y + ε) * ε := add_le_add first second

end FrameGramOfTransport

open FrameGramOfTransport in
theorem frame_gram_of_transport : FrameGramOfTransport := by
  intro hNLe p _ _ W n ζ ξ κ _ _ hex hPushforward hStepError A σ _ _ _ _ Z w a b fibreInterpInt hw
  obtain ⟨κ₁, l, hZeta⟩ := hex.zeta
  obtain ⟨E, hE, hEApprox⟩ := hStepError (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (ResidueClosureWittVectors p)))
    (fun i => if i then a else b) fibreInterpInt hw fun _ => isFrame_one σ
  have hG := hZeta.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |pairing2 (ξ Z w a) (ξ Z w b) - G| ≤
      (norm2 (ξ Z w a) + norm2 (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := hEApprox ε hε
    have hApproxTransfer : ∀ c : σ × Fin n → ℝ≥0, ControlledApprox (mapFilt hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (mapFilt hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hPushforward.base E c hE] at h
      exact (hNLe p W.M fun _ => mapFilt hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have hCoeffA := hApproxTransfer a (by simpa using hN true)
    have hCoeffB := hApproxTransfer b (by simpa using hN false)
    have hip : pairing2 (mapFilt hΦ (ζ E a)) (mapFilt hΦ (ζ E b)) = G := by
      rw [FiniteRankModel.inner_isoTransfer]; exact hG
    have := abs_gram_sub_le_of_dist_le (ξ Z w a) (ξ Z w b) _ _ hCoeffA hCoeffB
    rw [hip] at this
    nlinarith
  have h0 := nonpos_of_small_error_bound (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
