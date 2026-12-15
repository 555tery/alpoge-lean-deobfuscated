/- Reading edition
Combines conjugation-compatible approximation with explicit height and norm estimates to
construct archimedean frame data and uniformly bound the resulting forms.
-/

module
public import P.Arithmetic.L.LocalFrameReductionStatements
public import P.Arithmetic.C.ConjugationCompatibleInterpolationBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial ArithmeticCore.UniformSelection.Core Archimedean2

def archimedeanFrameConstant (δ k₂ c : ℕ) : ℕ := 40 * (c + 2) * (δ + 1) ^ 2 + 4 * k₂ + 8

section
variable {L η ζ A : Type} {E : ζ → Type} [Field L] [NumberField L] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] {𝒞 : LocalPolynomialData ℚ η ζ} (S : 𝒞.SplittingData (algebraMap ℚ L) A E) (a₀ : A)
  (τ : L →+* ℂ)

def LocalPolynomialData.SplittingData.inThetaConjugatePair (a : A) : Prop := τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))

def LocalPolynomialData.SplittingData.inRhoConjugatePair (i : ζ) (σ : E i) : Prop :=
  τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))

theorem LocalPolynomialData.SplittingData.rho_pair_of_theta_pair {a : A} (ha : S.inThetaConjugatePair a₀ τ a) (i : ζ) : S.inRhoConjugatePair a₀ τ i (S.s i a) := by
  have h1 := S.exceptionRateNNReal i a
  have h2 := S.exceptionRateNNReal i a₀
  rw [← aeval_def] at h1 h2
  unfold LocalPolynomialData.SplittingData.inRhoConjugatePair
  rw [← h1, ← h2]
  exact aeval_preserves_eq_or_conj τ _ ha

theorem LocalPolynomialData.SplittingData.norm_forms_le_of_frame_approx {δ k₁ k₂ c : ℕ} {B h NE : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ) (hc : Fintype.card η + Fintype.card ζ ≤ c)
    (hD : 𝒞.D ≠ 0) (hNoCurve : 2 * B + 2 * δ + 2 ≤ NE)
    (hbe : ∀ a, ‖τ (aeval (S.Θ a) 𝒞.be / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy : ∀ j a, ‖τ (aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hz : ∀ i σ, ‖τ (aeval (S.ρ i σ) (𝒞.extraSets i) / (𝒞.D : L))‖ ≤ Real.exp B)
    (hy0 : ∀ j, ‖τ (aeval (S.Θ a₀) (𝒞.y j) / (𝒞.D : L))‖ ≤ Real.exp h)
    (hZNonneg3 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) (𝒞.extraSets i) / (𝒞.D : L))‖ ≤ Real.exp h)
    {θ e' : ζ → ℚ[X]} {e : ℚ[X]} {β : ℚ}
    (hβ : ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ ≤ β)
    (hBetaLeB : Real.exp (-B) ≤ ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖)
    (hProd : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1)
    (hSeparated2 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖)
    (hEpLower : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (hEpLeTwo : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2)
    (hEpLowerHalf : ∀ i σ, S.inRhoConjugatePair a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖)
    (hEpSmall : ∀ i σ, ¬ S.inRhoConjugatePair a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B))
    (hELeTwo : ∀ a, S.inThetaConjugatePair a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2)
    (hSmallOff : ∀ a, ¬ S.inThetaConjugatePair a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE))
    (hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖)
    (T : LocalFrame L η ζ A E) (hT : (S.fillSegmentVertices θ e' e 1 β).AdmissibleScale T) (hWithin2 : T.withinBounds k₁ k₂) :
    ∀ t ∈ T.forms2, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) := by
  obtain ⟨hs, hvp, hBetaT, hi, ha⟩ := hT
  dsimp only [LocalPolynomialData.SplittingData.fillSegmentVertices, LocalPolynomialData.fillSegmentVertices] at hs hvp hBetaT hi ha
  rw [map_one] at hvp
  obtain ⟨hBoundsLeft2, hBoundsMid, hBoundsAux⟩ := hWithin2
  have hD' : (𝒞.D : L) ≠ 0 := by exact_mod_cast hD
  have hAlgebraMapD : algebraMap ℚ L 𝒞.D = (𝒞.D : L) := eq_ratCast _ _
  have hEvalTheta : ∀ i σ, T.exceptionRateNNReal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => by rw [(hi i σ).1, aeval_def]
  have hEvalEp : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => by rw [(hi i σ).2.1, aeval_def]
  have hzBound3 : ∀ i σ, T.z i σ = aeval (S.ρ i σ) (𝒞.extraSets i) / (𝒞.D : L) := fun i σ => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapD, (hi i σ).2.2, aeval_def]
  have hPairMaxEstimate : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => by rw [(ha a).1, aeval_def]
  have hEvalBe : ∀ a, T.be a = aeval (S.Θ a) 𝒞.be / (𝒞.D : L) := fun a => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapD, (ha a).2.1, aeval_def]
  have hyT : ∀ j a, T.y j a = aeval (S.Θ a) (𝒞.y j) / (𝒞.D : L) := fun j a => by
    rw [eq_div_iff hD', mul_comm, ← hAlgebraMapD, (ha a).2.2 j, aeval_def]
  have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have h3 : (1 : ℝ) ≤ 3 ^ δ := one_le_pow₀ (by norm_num)
  have hThreePowLe : (3 : ℝ) ^ δ ≤ Real.exp (2 * δ) := three_pow_le_exp_two_mul δ
  have hDeltaBound2 : (δ : ℝ) + 1 ≤ 3 ^ δ := nat_add_one_le_three_pow δ
  have hApprox3 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hTowerMono : 1 ≤ Real.exp B := Real.one_le_exp hB
  have hSmallE : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hBLe2 : Real.exp B * Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
  have hNz2 : 0 < ‖τ (aeval (S.Θ a₀) 𝒞.be / (𝒞.D : L))‖ := (Real.exp_pos _).trans_le hBetaLeB
  have hBetaPos3 : (0 : ℝ) < β := hNz2.trans_le hβ
  have hg' : ∀ i σ, (1 / 3 : ℝ) ^ δ ≤ ‖τ (T.g' i σ)‖ := by
    intro i σ
    unfold LocalFrame.g'
    rw [map_prod, norm_prod]
    calc (1 / 3 : ℝ) ^ δ ≤ (1 / 3) ^ (Finset.univ.erase σ).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i))
      _ = ∏ perm7 ∈ Finset.univ.erase σ, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ' hσ' => by
          rw [map_sub, hEvalTheta, hEvalTheta]; exact hSeparated2 i σ σ' (Finset.ne_of_mem_erase hσ').symm
  have hValPos9 : (0 : ℝ) < (1 / 3) ^ δ := by positivity
  have hInvPow4 : 1 / (1 / 3 : ℝ) ^ δ = 3 ^ δ := by rw [one_div_pow, one_div_one_div]
  have hia : ∀ i a, ‖τ (T.ia i a)‖ ≤ 3 ^ δ := fun i a => by
    rw [← hInvPow4]; exact norm_le_inv_of_mul_eq_one τ hValPos9 (by rw [(hBoundsLeft2 i a).1, hvp]) (hg' i (T.s i a))
  have hib : ∀ i a, ‖τ (T.ib i a)‖ ≤ 3 ^ δ * Real.exp (B + 2) := by
    intro i a
    have affine_height_le_projection_add_const : Real.exp (-B - 2) * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, hEvalEp]
      exact mul_le_mul (hEpLower _ _) (hg' _ _) hValPos9.le (norm_nonneg _)
    refine (norm_le_inv_of_mul_eq_one τ (by positivity) (by rw [(hBoundsLeft2 i a).2, hvp]) affine_height_le_projection_add_const).trans (le_of_eq ?_)
    rw [show -B - 2 = -(B + 2) by ring, Real.exp_neg, one_div_pow]
    field_simp <;> ring
  have hIbBound : ∀ i a, S.inThetaConjugatePair a₀ τ a → ‖τ (T.ib i a)‖ ≤ 2 * 3 ^ δ := by
    intro i a hb
    have affine_height_le_projection_add_const : 1 / 2 * (1 / 3) ^ δ ≤ ‖τ (T.ep' i (T.s i a) * T.g' i (T.s i a))‖ := by
      rw [map_mul, norm_mul, hEvalEp, hs]
      exact mul_le_mul (hEpLowerHalf _ _ (S.rho_pair_of_theta_pair a₀ τ hb i)) (by rw [← hs]; exact hg' _ _) hValPos9.le
        (norm_nonneg _)
    refine (norm_le_inv_of_mul_eq_one τ (by positivity) (by rw [(hBoundsLeft2 i a).2, hvp]) affine_height_le_projection_add_const).trans (le_of_eq ?_)
    rw [one_div_pow]
    field_simp <;> ring
  have hNormV : ‖τ T.binaryEncode‖ ≤ 2 := by
    have h := norm_le_inv_of_mul_eq_one τ (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hBoundsAux, hvp])
      (by simp only [hPairMaxEstimate]; exact hsum)
    norm_num at h; exact h
  have hTauBeta : ‖τ T.β‖ = β := by
    rw [hBetaT, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg hBetaPos3.le]
  have hQLower2 : ∀ a, ‖τ (T.coeff12 a)‖ * β = ‖τ (T.be a)‖ := by
    intro a
    have h := congrArg (fun x => ‖τ x‖) (hBoundsMid a)
    simp only [hvp, one_pow, mul_one, map_mul, norm_mul, hTauBeta] at h
    exact h
  have hShiftedBound2 : ∀ a, ‖τ (T.coeff12 a)‖ ≤ Real.exp (2 * B) := by
    intro a
    have h1 := hQLower2 a
    rw [hEvalBe] at h1
    have h2 := hbe a
    have hqPos2 := norm_nonneg (τ (T.coeff12 a))
    have : ‖τ (T.coeff12 a)‖ * Real.exp (-B) ≤ Real.exp B :=
      (mul_le_mul_of_nonneg_left (hBetaLeB.trans hβ) hqPos2).trans (h1.le.trans h2)
    rw [show 2 * B = B + B by ring, Real.exp_add]
    calc ‖τ (T.coeff12 a)‖ = ‖τ (T.coeff12 a)‖ * Real.exp (-B) * Real.exp B := by
          rw [mul_assoc, mul_comm (Real.exp (-B)), hBLe2, mul_one]
      _ ≤ Real.exp B * Real.exp B := mul_le_mul_of_nonneg_right this (Real.exp_pos B).le
  have hShiftedLeOne : ∀ a, S.inThetaConjugatePair a₀ τ a → ‖τ (T.coeff12 a)‖ ≤ 1 := by
    intro a hb
    have h1 := hQLower2 a
    rw [hEvalBe, norm_aeval_div_eq_of_eq_or_conj τ _ _ hb] at h1
    exact le_of_mul_le_mul_right (by linarith : ‖τ (T.coeff12 a)‖ * β ≤ 1 * β) hBetaPos3
  set G := Real.exp (h + 2 * δ + 3) with hG
  have hGDivE : G = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by rw [hG, ← Real.exp_add, ← Real.exp_add]
  have hTwoLeE : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
  have hGOne : 4 * 3 ^ δ * Real.exp h ≤ G := by
    rw [hGDivE]
    have hFourthPower : 4 * 3 ^ δ ≤ Real.exp 3 * Real.exp (2 * δ) := mul_le_mul hSmallE hThreePowLe (by positivity) (by positivity)
    calc 4 * 3 ^ δ * Real.exp h ≤ Real.exp 3 * Real.exp (2 * δ) * Real.exp h :=
          mul_le_mul_of_nonneg_right hFourthPower (Real.exp_pos h).le
      _ = Real.exp h * Real.exp (2 * δ) * Real.exp 3 := by ring
  have hGCube : (3 : ℝ) ^ δ ≤ G := by
    have : (3 : ℝ) ^ δ * 1 ≤ 3 ^ δ * (4 * Real.exp h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hGSq : 2 * Real.exp h ≤ G := by
    have : 2 * Real.exp h ≤ 4 * 3 ^ δ * Real.exp h := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos h).le
    linarith
  have hTwoLeG2 : (2 : ℝ) ≤ G := by linarith
  have hYY : ∀ j a, ‖τ (T.auxCoord2 j a)‖ ≤ G := by
    intro j a
    obtain ⟨w, hw, hw'⟩ := T.exists_coordFunction_factor j a
    rw [hw, map_mul, norm_mul, hPairMaxEstimate]
    by_cases hb : S.inThetaConjugatePair a₀ τ a
    · have hThree : 2 * 3 ^ δ ≤ 2 * 3 ^ δ * Real.exp h := le_mul_of_one_le_right (by positivity) hApprox3
      have hMulBound3 : Real.exp h ≤ 2 * 3 ^ δ * Real.exp h :=
        le_mul_of_one_le_left (Real.exp_pos h).le (by linarith)
      have hwb : ‖τ w‖ ≤ 2 * 3 ^ δ * Real.exp h := by
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [hShiftedLeOne a hb]
        · rw [hyT, norm_aeval_div_eq_of_eq_or_conj τ _ _ hb]; linarith [hy0 l]
        · rw [hEvalTheta]; linarith [hProd i (T.s i a)]
        · linarith [hia i a]
        · linarith [hIbBound i a hb]
      have he := hELeTwo a hb
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ 2 * (2 * 3 ^ δ * Real.exp h) :=
            mul_le_mul he hwb (norm_nonneg _) (by norm_num)
        _ ≤ G := by linarith
    · have hwb : ‖τ w‖ ≤ 3 ^ δ * Real.exp (2 * B + 2) := by
        have hx : Real.exp B ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx2 : Real.exp (2 * B) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx3 : Real.exp (B + 2) ≤ Real.exp (2 * B + 2) := Real.exp_le_exp.mpr (by linarith)
        have hx1 : 1 ≤ Real.exp (2 * B + 2) := Real.one_le_exp (by linarith)
        have hK1 : (3 : ℝ) ^ δ ≤ 3 ^ δ * Real.exp (2 * B + 2) := le_mul_of_one_le_right (by positivity) hx1
        have hKx : Real.exp (2 * B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le h3
        have hKBound5 : 3 ^ δ * Real.exp (B + 2) ≤ 3 ^ δ * Real.exp (2 * B + 2) :=
          mul_le_mul_of_nonneg_left hx3 (by positivity)
        rcases hw' with rfl | rfl | rfl | ⟨l, rfl⟩ | ⟨i, rfl | rfl | rfl⟩
        · rw [map_one, norm_one]; linarith
        · rw [hvp, map_one, norm_one]; linarith
        · linarith [hShiftedBound2 a]
        · rw [hyT]; linarith [hy l a]
        · rw [hEvalTheta]; linarith [hProd i (T.s i a)]
        · linarith [hia i a]
        · linarith [hib i a]
      have he := hSmallOff a hb
      have hOff2 : Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) ≤ 1 := by
        calc Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2))
            ≤ Real.exp (-NE) * (Real.exp (2 * δ) * Real.exp (2 * B + 2)) := by gcongr
          _ = Real.exp (-NE + 2 * δ + (2 * B + 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖τ (aeval (S.Θ a) e)‖ * ‖τ w‖ ≤ Real.exp (-NE) * (3 ^ δ * Real.exp (2 * B + 2)) :=
            mul_le_mul he hwb (norm_nonneg _) (by positivity)
        _ ≤ G := hOff2.trans (by linarith)
  have hThetaLeG3 : ∀ i σ, ‖τ (T.exceptionRateNNReal i σ)‖ ≤ G := fun i σ => by rw [hEvalTheta]; linarith [hProd i σ]
  have hEpLeG : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G := fun i σ => by rw [hEvalEp]; linarith [hEpLeTwo i σ]
  have hEpZLeG : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G := by
    intro i σ
    rw [map_mul, norm_mul, hEvalEp, hzBound3]
    by_cases hb : S.inRhoConjugatePair a₀ τ i σ
    · rw [norm_aeval_div_eq_of_eq_or_conj τ _ _ hb]
      calc _ ≤ 2 * Real.exp h := mul_le_mul (hEpLeTwo i σ) (hZNonneg3 i) (norm_nonneg _) (by norm_num)
        _ ≤ G := hGSq
    · calc _ ≤ Real.exp (-B) * Real.exp B := mul_le_mul (hEpSmall i σ hb) (hz i σ) (norm_nonneg _) (by positivity)
        _ ≤ G := by rw [mul_comm, hBLe2]; linarith
  have hEncodeLeG : ‖τ T.binaryEncode‖ ≤ G := by linarith
  exact T.norm_forms_le_of_coord_bounds τ δ c G (by linarith) hA hE hc hYY hThetaLeG3 hEpLeG hEpZLeG hEncodeLeG

end

namespace Archimedean2

theorem linear_le_archimedeanFrameConstant (δ k₂ c : ℕ) : (38 * δ + 4 * k₂ + 8 : ℝ) ≤ archimedeanFrameConstant δ k₂ c := by
  unfold archimedeanFrameConstant
  push_cast
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]

theorem interpolation_height_le_frame_bound {δ k₂ c : ℕ} {B X n : ℝ} (hB : 0 ≤ B) (hX : X ≤ 2 * B + 2 * δ + 2 * k₂ + 2)
    (hnNonneg : 0 ≤ n) (hn : n ≤ δ) : 2 * (X + 6 * n * (B + 2)) ≤ archimedeanFrameConstant δ k₂ c * (B + 1) := by
  have hC := linear_le_archimedeanFrameConstant δ k₂ c
  have h1 : n * B ≤ δ * B := mul_le_mul_of_nonneg_right hn hB
  have h2 : (38 * δ + 4 * k₂ + 8 : ℝ) * (B + 1) ≤ archimedeanFrameConstant δ k₂ c * (B + 1) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  nlinarith [mul_nonneg hd hB, mul_nonneg hk hB]

theorem forms_bound_le_exp_frame_bound (δ k₂ c : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3)) ^ ((3 * c + 5) * (δ + 1)) ≤
      Real.exp (archimedeanFrameConstant δ k₂ c * (h + 1)) := by
  have hd : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hk : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have h2 : 2 * ((δ : ℝ) + 1) ≤ Real.exp (δ + 1) := by
    have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
    norm_num at h1
    have := two_pow_le_exp (δ + 1)
    push_cast at this
    rw [pow_succ] at this
    linarith
  have hbase : 2 * ((δ : ℝ) + 1) * Real.exp (h + 2 * δ + 3) ≤ Real.exp (h + 3 * δ + 4) := by
    calc _ ≤ Real.exp (δ + 1) * Real.exp (h + 2 * δ + 3) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (h + 3 * δ + 4) := by rw [← Real.exp_add]; congr 1; ring
  have hMainBound2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) ≤ archimedeanFrameConstant δ k₂ c := by
    unfold archimedeanFrameConstant
    push_cast
    nlinarith [mul_nonneg hc (mul_nonneg hd hd), mul_nonneg hc hd, mul_nonneg hd hd]
  have hm0 : (0 : ℝ) ≤ (3 * c + 5) * (δ + 1) := by positivity
  have hm1 : ((3 * c + 5 : ℝ) * (δ + 1)) ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) :=
    le_mul_of_one_le_right hm0 (by linarith)
  have e1 : ((3 * c + 5 : ℝ) * (δ + 1)) * h ≤ ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h :=
    mul_le_mul_of_nonneg_right hm1 hh
  have e2 : ((3 * c + 5 : ℝ) * (δ + 1)) * (3 * δ + 4) * h ≤ archimedeanFrameConstant δ k₂ c * h :=
    mul_le_mul_of_nonneg_right hMainBound2 hh
  calc _ ≤ Real.exp (h + 3 * δ + 4) ^ ((3 * c + 5) * (δ + 1)) := pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp ((((3 * c + 5) * (δ + 1) : ℕ) : ℝ) * (h + 3 * δ + 4)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        rw [Real.exp_le_exp]
        push_cast
        nlinarith

end Archimedean2

theorem archimedean_frame_with_explicit_bound (hA4 : archimedeanApproxInterpolant) (δ k₁ k₂ c : ℕ) (hk : 0 < k₂) :
    ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : LocalPolynomialData ℚ η ζ)
    (S : 𝒞.SplittingData (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.extraSets i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.extraSets i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, Small2 δ ((archimedeanFrameConstant δ k₂ c : ℕ) * (B + 1)) θ e' e vp β ∧ (S.fillSegmentVertices θ e' e vp β).GeneralPosition2 k₂ ∧
      (∀ T, (S.fillSegmentVertices θ e' e vp β).AdmissibleScale T → T.withinBounds k₁ k₂ → ∀ t ∈ T.forms2, ‖τ t‖ ≤ Real.exp ((archimedeanFrameConstant δ k₂ c : ℕ) * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ τ B h hA hE hc hD hB hh v hΘ hρ hOffNe hy0 hZNonneg3
  classical
  simp only [v] at hΘ hρ hOffNe hy0 hZNonneg3 ⊢
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hThreePowLe : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hExpAux4 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hThreePowLe
  have hNonemptyAux : ∀ i, (1 : ℝ) ≤ Fintype.card (E i) := fun i => by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.s i a₀⟩
  have hNeBot : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hCardLeDelta : ∀ i, (Fintype.card (E i) : ℝ) ≤ δ := fun i => by exact_mod_cast hE i
  have hDelta : (Fintype.card A : ℝ) ≤ δ := by exact_mod_cast hA
  have hDeltaNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hkReal : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have hInterpPoly : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧ HasHeightBound b (2 + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Real.exp (-2) := fun i =>
    approximate_conjugation_equivariant hA4 (stepFiberOfSplit (𝒞.secondaryRate i) (S.ρ i) (S.inj.2 i) (S.exists_iterated_contraction.2 i) (S.s i a₀)) τ B 2
      (conjugateRankLabel fun σ => τ (S.ρ i σ)) hB (by norm_num) (conjugateRankLabel_conj _)
      (exists_conjugate_root_index τ (𝒞.secondaryRate i) (S.ρ i) (S.exists_iterated_contraction.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_conjugateRankLabel_le_card (fun σ => τ (S.ρ i σ)) σ).trans (by linarith [hNonemptyAux i])⟩)
      (fun σ σ' hNonzero => (hρ i σ).2.2 σ' (Ne.symm hNonzero))
  choose θ hDegreePull hDegI hSepAux3 using hInterpPoly
  have hr1 : |Real.exp (-B - 1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hInterpPolyAux : ∀ i, ∃ b : ℚ[X], b.degree < Fintype.card (E i) ∧
      HasHeightBound b ((B + 2) + 6 * Fintype.card (E i) * (B + 2)) ∧
      ∀ σ, ‖τ (aeval (S.ρ i σ) b) - conjugatePairValue (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1)) (τ (S.ρ i σ))‖ ≤
        Real.exp (-(B + 2)) := fun i =>
    approximate_conjugation_equivariant hA4 (stepFiberOfSplit (𝒞.secondaryRate i) (S.ρ i) (S.inj.2 i) (S.exists_iterated_contraction.2 i) (S.s i a₀)) τ B (B + 2)
      (conjugatePairValue (τ (S.ρ i (S.s i a₀))) 1 (Real.exp (-B - 1))) hB (by linarith) (orbit_indicator_conj _ _ _)
      (exists_conjugate_root_index τ (𝒞.secondaryRate i) (S.ρ i) (S.exists_iterated_contraction.2 i))
      (fun σ => ⟨(hρ i σ).1, (norm_orbit_indicator_le_one _ (by simp) hr1 _).trans (by linarith [hNonemptyAux i])⟩)
      (fun σ σ' hNonzero => (hρ i σ).2.2 σ' (Ne.symm hNonzero))
  choose e' hDegLtI hDegJ hEpCasesAux using hInterpPolyAux
  obtain ⟨NE, hNoCurve⟩ : ∃ x : ℝ, x = 2 * B + 2 * δ + 2 * k₂ + 2 := ⟨_, rfl⟩
  obtain ⟨e, heDegree, hDegA, hIndicatorApply⟩ : ∃ b : ℚ[X], b.degree < Fintype.card A ∧
      HasHeightBound b (NE + 6 * Fintype.card A * (B + 2)) ∧
      ∀ a, ‖τ (aeval (S.Θ a) b) - conjugatePairValue (τ (S.Θ a₀)) 1 0 (τ (S.Θ a))‖ ≤ Real.exp (-NE) :=
    approximate_conjugation_equivariant hA4 (stepFiberOfSplit 𝒞.W S.Θ S.inj.1 S.exists_iterated_contraction.1 a₀) τ B NE (conjugatePairValue (τ (S.Θ a₀)) 1 0) hB
      (by rw [hNoCurve]; linarith) (orbit_indicator_conj _ _ _) (exists_conjugate_root_index τ 𝒞.W S.Θ S.exists_iterated_contraction.1)
      (fun a => ⟨(hΘ a).1, (norm_orbit_indicator_le_one _ (by simp) (by simp) _).trans (by linarith)⟩)
      (fun a a' hNonzero => (hΘ a).2.2.2 a' (Ne.symm hNonzero))
  obtain ⟨β, hBetaLe, hBetaLower, hBetaScaleLeH⟩ := exists_rat_between_self_and_double _ B hB hOffNe (hΘ a₀).2.1
  have hBetaPos3 : (0 : ℝ) < β := ((Real.exp_pos _).trans_le hOffNe).trans_le hBetaLe
  have hBeta : β ≠ 0 := by exact_mod_cast hBetaPos3.ne'
  have hProd : ∀ i σ, ‖τ (aeval (S.ρ i σ) (θ i))‖ ≤ δ + 1 := by
    intro i σ
    have h1 := norm_sub_norm_le (τ (aeval (S.ρ i σ) (θ i))) (conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
    have h2 : ‖conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))‖ ≤ Fintype.card (E i) := norm_conjugateRankLabel_le_card _ σ
    linarith [hSepAux3 i σ, hCardLeDelta i]
  have hSeparated2 : ∀ i σ σ', σ ≠ σ' → 1 / 3 ≤ ‖τ (aeval (S.ρ i σ) (θ i)) - τ (aeval (S.ρ i σ') (θ i))‖ := by
    intro i σ σ' hNonzero
    have h3 : 1 ≤ ‖conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)) -
        conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ'))‖ :=
      one_le_norm_rankLabel_sub (fun σ => τ (S.ρ i σ)) (τ.injective.comp (S.inj.2 i)) hNonzero
    have h4 := norm_sub_le_norm_sub_add_norm_sub (conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ)))
      (τ (aeval (S.ρ i σ) (θ i))) (conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (τ (aeval (S.ρ i σ) (θ i))) (τ (aeval (S.ρ i σ') (θ i)))
      (conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ')))
    have h6 := norm_sub_rev (conjugateRankLabel (fun σ => τ (S.ρ i σ)) (τ (S.ρ i σ))) (τ (aeval (S.ρ i σ) (θ i)))
    linarith [hSepAux3 i σ, hSepAux3 i σ']
  have hExpSplit : Real.exp (-B - 1) = Real.exp (-B - 2) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have hExpSplitB : Real.exp (-B) = Real.exp (-B - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have hExpNeg3 : Real.exp (-(B + 2)) = Real.exp (-B - 2) := by ring_nf
  have hx0 : 0 < Real.exp (-B - 2) := Real.exp_pos _
  have hxa : Real.exp (-B - 2) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans hExpAux4
  have hxe : 2 * Real.exp (-B - 2) ≤ Real.exp (-B - 2) * Real.exp 1 := by nlinarith
  have hee : Real.exp 1 + 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
  have hExpMulLe : Real.exp (-B - 2) * (Real.exp 1 + 1) ≤ Real.exp (-B - 2) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left hee hx0.le
  have hB1 : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hEpCases : ∀ i σ, (S.inRhoConjugatePair a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - 1‖ ≤ Real.exp (-B - 2)) ∧
      (¬ S.inRhoConjugatePair a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i)) - (Real.exp (-B - 1) : ℂ)‖ ≤ Real.exp (-B - 2)) := by
    intro i σ
    have h := hEpCasesAux i σ
    rw [hExpNeg3] at h
    constructor
    · intro hb
      have hb' : τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨ τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀))) := hb
      rwa [conjugatePairValue, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
    · intro hb
      have hb' : ¬ (τ (S.ρ i σ) = τ (S.ρ i (S.s i a₀)) ∨
          τ (S.ρ i σ) = starRingEnd ℂ (τ (S.ρ i (S.s i a₀)))) := hb
      rwa [conjugatePairValue, ite_cond_eq_false _ _ (eq_false hb')] at h
  have hnr : ‖((Real.exp (-B - 1) : ℝ) : ℂ)‖ = Real.exp (-B - 2) * Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hExpSplit]
  have hEpLowerHalf : ∀ i σ, S.inRhoConjugatePair a₀ τ i σ → 1 / 2 ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ hb
    have h := (hEpCases i σ).1 hb
    have := norm_sub_norm_le (1 : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hEpSmall : ∀ i σ, ¬ S.inRhoConjugatePair a₀ τ i σ → ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ Real.exp (-B) := by
    intro i σ hb
    have h := (hEpCases i σ).2 hb
    have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) ((Real.exp (-B - 1) : ℝ) : ℂ)
    rw [hnr] at this
    rw [hExpSplitB, hExpSplit]
    linarith
  have hEpLower : ∀ i σ, Real.exp (-B - 2) ≤ ‖τ (aeval (S.ρ i σ) (e' i))‖ := by
    intro i σ
    by_cases hb : S.inRhoConjugatePair a₀ τ i σ
    · linarith [hEpLowerHalf i σ hb]
    · have h := (hEpCases i σ).2 hb
      have := norm_sub_norm_le ((Real.exp (-B - 1) : ℝ) : ℂ) (τ (aeval (S.ρ i σ) (e' i)))
      rw [hnr, norm_sub_rev] at this
      linarith
  have hEpLeTwo : ∀ i σ, ‖τ (aeval (S.ρ i σ) (e' i))‖ ≤ 2 := by
    intro i σ
    by_cases hb : S.inRhoConjugatePair a₀ τ i σ
    · have h := (hEpCases i σ).1 hb
      have := norm_sub_norm_le (τ (aeval (S.ρ i σ) (e' i))) 1
      rw [norm_one] at this
      linarith
    · linarith [hEpSmall i σ hb]
  have hExpNegLeOne : Real.exp (-NE) ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hNoCurve]; linarith)
  have hNearOne : ∀ a, S.inThetaConjugatePair a₀ τ a → ‖τ (aeval (S.Θ a) e) - 1‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀)) := hb
    have h := hIndicatorApply a
    rwa [conjugatePairValue, ite_cond_eq_true _ _ (eq_true hb'), Complex.ofReal_one] at h
  have hSmallOff : ∀ a, ¬ S.inThetaConjugatePair a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ Real.exp (-NE) := by
    intro a hb
    have hb' : ¬ (τ (S.Θ a) = τ (S.Θ a₀) ∨ τ (S.Θ a) = starRingEnd ℂ (τ (S.Θ a₀))) := hb
    have h := hIndicatorApply a
    rwa [conjugatePairValue, ite_cond_eq_false _ _ (eq_false hb'), Complex.ofReal_zero, sub_zero] at h
  have hELeTwo : ∀ a, S.inThetaConjugatePair a₀ τ a → ‖τ (aeval (S.Θ a) e)‖ ≤ 2 := by
    intro a hb
    have h := hNearOne a hb
    have := norm_sub_norm_le (τ (aeval (S.Θ a) e)) 1
    rw [norm_one] at this
    linarith
  have hUpper : Fintype.card A * (k₂ * 2 ^ k₂) * Real.exp (-NE) ≤ 1 / 2 := by
    have hA2 : (Fintype.card A : ℝ) ≤ Real.exp δ := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) δ
      norm_num at h1
      linarith [two_pow_le_exp δ]
    have hkBound6 : (k₂ : ℝ) * 2 ^ k₂ ≤ Real.exp (2 * k₂) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k₂
      norm_num at h1
      have h2 := two_pow_le_exp k₂
      have h3 : (k₂ : ℝ) * 2 ^ k₂ ≤ 2 ^ k₂ * 2 ^ k₂ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h4 : (2 : ℝ) ^ k₂ * 2 ^ k₂ ≤ Real.exp k₂ * Real.exp k₂ := mul_le_mul h2 h2 (by positivity) (by positivity)
      rw [show (2 : ℝ) * k₂ = k₂ + k₂ by ring, Real.exp_add]
      linarith
    calc (Fintype.card A : ℝ) * (k₂ * 2 ^ k₂) * Real.exp (-NE)
        ≤ Real.exp δ * Real.exp (2 * k₂) * Real.exp (-NE) := by gcongr
      _ = Real.exp (-(2 * B + δ + 2)) := by rw [← Real.exp_add, ← Real.exp_add, hNoCurve]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by linarith
  have hSum := half_le_norm_power_sum_indicator (fun a => τ (aeval (S.Θ a) e)) (S.inThetaConjugatePair a₀ τ) a₀ (Or.inl rfl)
    (Real.exp (-NE)) hExpNegLeOne k₂ hk hNearOne hSmallOff hUpper
  have hsum : 1 / 2 ≤ ‖τ (∑ a, aeval (S.Θ a) e ^ k₂)‖ := by
    rw [map_sum]; simpa only [map_pow] using hSum
  refine ⟨θ, e', e, 1, β, ?_, ?_, ?_, ?_⟩
  ·
    have hOneLe2 : (1 : ℝ) ≤ archimedeanFrameConstant δ k₂ c := by have := linear_le_archimedeanFrameConstant δ k₂ c; linarith
    refine ⟨?_, ?_, ?_⟩
    · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ha)
      · exact ⟨(hDegreePull i).trans_le (by exact_mod_cast hE i), fun k => (logHeight_coeff_le_twice (hDegI i) k).trans
          (interpolation_height_le_frame_bound hB (by linarith) (by positivity) (hCardLeDelta i))⟩
      · exact ⟨(hDegLtI i).trans_le (by exact_mod_cast hE i), fun k => (logHeight_coeff_le_twice (hDegJ i) k).trans
          (interpolation_height_le_frame_bound hB (by linarith) (by positivity) (hCardLeDelta i))⟩
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact ⟨heDegree.trans_le (by exact_mod_cast hA), fun k => (logHeight_coeff_le_twice hDegA k).trans
          (interpolation_height_le_frame_bound hB (by rw [hNoCurve]) (by positivity) hDelta)⟩
    · rw [Height.logHeight₁_one]; exact mul_nonneg (by positivity) (by linarith)
    · exact hBetaScaleLeH.trans (le_mul_of_one_le_left (by linarith) hOneLe2)
  ·
    dsimp only [LocalPolynomialData.SplittingData.GeneralPosition2, LocalPolynomialData.SplittingData.fillSegmentVertices, LocalPolynomialData.fillSegmentVertices]
    refine ⟨(_root_.map_ne_zero _).mpr hD, by simp, (_root_.map_ne_zero _).mpr hBeta, ?_, ?_, ?_⟩
    · intro i σ σ' hσ
      by_contra hNonzero
      have h := hSeparated2 i σ σ' hNonzero
      simp only [← aeval_def] at hσ
      rw [hσ, sub_self, norm_zero] at h
      linarith
    · intro i σ h0
      have h := hEpLower i σ
      rw [aeval_def, h0, map_zero, norm_zero] at h
      linarith
    · intro h0
      have h := hsum
      simp only [aeval_def] at h
      rw [h0, map_zero, norm_zero] at h
      linarith
  ·
    intro T hT hWithin2 t ht
    have hNELower : 2 * B + 2 * δ + 2 ≤ NE := by rw [hNoCurve]; linarith
    exact (S.norm_forms_le_of_frame_approx a₀ τ hB hh hA hE hc hD hNELower (fun a => (hΘ a).2.1) (fun j a => (hΘ a).2.2.1 j)
      (fun i σ => (hρ i σ).2.1) hy0 hZNonneg3 hBetaLe hOffNe hProd hSeparated2 hEpLower hEpLeTwo hEpLowerHalf hEpSmall hELeTwo hSmallOff hsum T hT hWithin2
      t ht).trans (forms_bound_le_exp_frame_bound δ k₂ c hh)
  ·
    rw [abs_of_pos hBetaPos3]; exact hBetaLower

theorem archimedean_interpolation_from_descent : archimedeanInterpolationFromDescent := fun _ hA4 δ k₁ k₂ c hk => ⟨archimedeanFrameConstant δ k₂ c, archimedean_frame_with_explicit_bound hA4 δ k₁ k₂ c hk⟩

end ArithmeticCore.UniformSelection.Loc
