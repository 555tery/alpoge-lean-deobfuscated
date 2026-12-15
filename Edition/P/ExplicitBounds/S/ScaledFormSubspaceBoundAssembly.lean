/- Reading edition
Uses a gap in successive minima to find either a vanishing form or a rigid subspace
containing the point, then derives a bounded-height annihilator.
-/

import P.ExplicitBounds.S.SubspaceTheoremFinalAssembly
import P.ExplicitBounds.V.VectorHeightAndFrameNormProperties
import P.ExplicitBounds.L.LocalShiftsAndFrameLogBounds
import P.ExplicitBounds.W.WedgeRigidityAndInitialSpans
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}


set_option maxHeartbeats 600000 in
theorem exceptional_subspace_of_minima_gap : ExceptionalSubspaceAssembly := by
  intro G C₃ C₇ Cₛ pointScalingFactor hMin hMk hGapForcesRigidity hSc hSP hGapBoundsWedgeHeight n R d t hn K
      _ _ hd L T infiniteRowIndex finiteRowIndex hF x hx hlhs hA
  obtain ⟨hHs, hLhsScaleInvariant, hHeightRelations, -, -, -, hHeightProps, hMinimaPositiveMonotone⟩ := height_and_frame_norm_properties
  by_cases hD0 : (∃ w i, L (infiniteRowIndex w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (finiteRowIndex v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hWitness, i, h0⟩
    · exact ⟨infiniteRowIndex w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨finiteRowIndex v i, (hF.2 v hWitness).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hDimPos : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (infiniteRowIndex w₀ ⟨0, hDimPos⟩)
  have hdPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, hPlaceLogNonneg, hListHeightNonneg, hOneLeHeightParameter⟩ := hHeightProps K n R L T
  obtain ⟨hRelativeHeightPos, hAffineHeightNonneg⟩ := hHeightRelations K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hDimPos
  have hOneLeListSize : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : subspaceHeightParameter L T = 1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T) := rfl
  obtain ⟨m, hm, hInt, hScaleBound⟩ := hSc n R d K hd L
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight2 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hScaledFormEntry : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hLPrimeHeight : HasIntegralHouseBound L' h₁ := by
    intro r j
    rw [hScaledFormEntry, hh₁]
    exact hInt r j
  have hHeightOneNonneg : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hHeightLeDiscr : h₁ ≤ (Cₛ n R d : ℝ) * subspaceHeightParameter L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  have hLogMLeHeightOne : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact hScaleBound r
  have hRowScalarsNe : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hScaledRowsIndependent : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hRowScalarsNe _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : PlacewiseLinearIndependent L' T infiniteRowIndex finiteRowIndex := ⟨fun w =>
      hScaledRowsIndependent _ (hF.1 w), fun v hWitness => hScaledRowsIndependent _ (hF.2 v hWitness)⟩
  obtain ⟨μ, hμ, hScaledCoordinatesIntegral, hScaledInfiniteNormLe, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (pointScalingFactor d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hCLeDiscr : c ≤ (pointScalingFactor d : ℝ) * subspaceHeightParameter L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at hScaledInfiniteNormLe
  rw [← hx', ← hc] at hμf
  have hScaledPointNe : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hScaledPointIntegral : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hScaledCoordinatesIntegral j
  have hScaledDotProduct : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (infiniteRowIndex w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hScaledDotProduct]
    exact mul_ne_zero (mul_ne_zero (hRowScalarsNe _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (finiteRowIndex v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hScaledDotProduct]
    exact mul_ne_zero (mul_ne_zero (hRowScalarsNe _) hμ) (hT v hWitness i)
  have hInfiniteDotNeZero : ∀ w i, L (infiniteRowIndex w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (finiteRowIndex v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hWitness i)
  have hgx' : absoluteLogProjectiveHeight x' = absoluteLogProjectiveHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsScaleEq : lhs L T infiniteRowIndex finiteRowIndex x' = lhs L T infiniteRowIndex finiteRowIndex x := by
    rw [hx']
    exact hLhsScaleInvariant K n R L T infiniteRowIndex finiteRowIndex x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => finiteLogShift v (L' (finiteRowIndex v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (infiniteRowIndex w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have hScaledPointAdmissible : x' ∈ locallyAdmissibleVectors (LocalFormMatrices.ofLinearForms L' T infiniteRowIndex
      finiteRowIndex) a := by
    rw [ha]
    exact mem_local_shift_point_of_integral L' T infiniteRowIndex finiteRowIndex (fun r j =>
        (hLPrimeHeight r j).1) hScaledPointIntegral hT'
  have hWeightedSupEqOne : weightedInfiniteNorm (LocalFormMatrices.ofLinearForms L' T infiniteRowIndex finiteRowIndex) b x' = 1 := by
    rw [hb]
    exact weighted_sup_eq_one_of_log_values L' T infiniteRowIndex finiteRowIndex hDimPos hI'
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogNLeN : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = absoluteLogProjectiveHeight x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := infinite_place_dot_product_le w (fun j => (hLPrimeHeight r j).2) x'
      have h2 := hScaledInfiniteNormLe w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm2 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (absoluteLogProjectiveHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hSZeroEq⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hShiftNonneg : 0 ≤ S₀ := by
    rw [hSZeroEq]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ absoluteLogProjectiveHeight x + S₀ := by
    rw [hB, hSZeroEq]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hOneLeListSize
    linarith
  have hbLeHeightAddSZero : ∀ w i, b w i ≤ absoluteLogProjectiveHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hNegSchemeBound : -logVolume (LocalFormMatrices.ofLinearForms L' T infiniteRowIndex finiteRowIndex) a b ≤
      d * (R * absoluteLogProjectiveHeight x + S₀) := by
    have h1 := neg_frame_log_sum_le L' T infiniteRowIndex finiteRowIndex hF' (fun r j =>
        (hLPrimeHeight r j).1) hScaledPointIntegral hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * absoluteLogProjectiveHeight x + S₀) := by
          rw [hB, hSZeroEq]
          ring
  obtain ⟨xs, lam, hSuccessiveMinima⟩ := hMin n R K L' T infiniteRowIndex finiteRowIndex hF' a b
  obtain ⟨hMinimaPos, hlm⟩ := hMinimaPositiveMonotone K n R L' T infiniteRowIndex finiteRowIndex hF' a b xs lam hSuccessiveMinima
  have hli : LinearIndependent K xs := hSuccessiveMinima.1
  have htop : spanFirstVectors xs n = ⊤ := initial_span_eq_top hli
  obtain ⟨firstSpanningIndex, hScaledPointInFirstSpan, hNoEarlierSpan⟩ : ∃ firstSpanningIndex,
      x' ∈ spanFirstVectors xs firstSpanningIndex ∧ ∀ k < firstSpanningIndex, x' ∉ spanFirstVectors xs k := by
    classical
    have hex : ∃ k, x' ∈ spanFirstVectors xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeMinIndex : 1 ≤ firstSpanningIndex := by
    rcases Nat.eq_zero_or_pos firstSpanningIndex with h0 | h0
    · rw [h0, initial_span_zero, Submodule.mem_bot] at hScaledPointInFirstSpan
      exact absurd hScaledPointInFirstSpan hScaledPointNe
    · exact h0
  have hMinIndexLeN : firstSpanningIndex ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact hNoEarlierSpan n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLastNeededMinimumLeOne : lam ⟨firstSpanningIndex - 1, by omega⟩ ≤ 1 := by
    have h1 := (hSuccessiveMinima.2 ⟨firstSpanningIndex - 1, by omega⟩).2.2 x' hScaledPointAdmissible
        (hNoEarlierSpan (firstSpanningIndex - 1) (by omega))
    rwa [hWeightedSupEqOne] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + pointScalingFactor d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hKappaEstimate : (exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold exceptionalSubspaceThreshold
    push_cast
    ring
  obtain ⟨hMPos, hMBound, hScaledGapCostLe, hRigidityCostLe, hSmallGapCostLe⟩ := explicit_size_factor_bounds
      (C₃ n R d) (C₇ n R d) (Cₛ n R d) (pointScalingFactor d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hScaledGapCostLe hRigidityCostLe hSmallGapCostLe
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRPowNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have hFactorNonneg : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have hLogHeightNonneg4 : (0 : ℝ) ≤ subspaceHeightParameter L T := by linarith
  have hXBoundImp : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * subspaceHeightParameter L T ≤ (exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor n R d t :
          ℝ) * subspaceHeightParameter L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hKappaEstimate]; linarith) hLogHeightNonneg4
  have hsS : heightDiscriminantBound K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * subspaceHeightParameter L T := by
    have e : heightDiscriminantBound K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have hTotalLeDiscr : heightDiscriminantBound K h₁ + Real.log (placesNormProduct T) + S₀ ≤ M * subspaceHeightParameter L T := by
    have e : heightDiscriminantBound K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have one_le_I_two : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * subspaceHeightParameter L T + Cₛ n R d * subspaceHeightParameter L T + pointScalingFactor d *
            subspaceHeightParameter L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * subspaceHeightParameter L T := le_mul_of_one_le_right (by linarith) hOneLeHeightParameter
      linarith
    have hScaledHeightLe : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + pointScalingFactor d)) *
        subspaceHeightParameter L T ≤ M * subspaceHeightParameter L T :=
      mul_le_mul_of_nonneg_right hMBound hLogHeightNonneg4
    have hHeightAux13 : 1 + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T) ≤ subspaceHeightParameter L T := by
      rw [hhh']
      linarith
    have hHeightEstimate2 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + pointScalingFactor d)) * subspaceHeightParameter L T =
        subspaceHeightParameter L T + Cₛ n R d * subspaceHeightParameter L T + R * (n * subspaceHeightParameter L T +
            Cₛ n R d * subspaceHeightParameter L T + pointScalingFactor d * subspaceHeightParameter L T) := by
      ring
    rw [e, hSZeroEq]
    linarith
  have hGMulBound : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (heightDiscriminantBound K h₁ + Real.log (placesNormProduct T) + S₀) ≤ absoluteLogProjectiveHeight x := by
    rw [← hg]
    have one_le_I_two : g * (heightDiscriminantBound K h₁ + Real.log (placesNormProduct T) + S₀) ≤ g * (M *
        subspaceHeightParameter L T) :=
      mul_le_mul_of_nonneg_left hTotalLeDiscr hg0
    have hScaledHeightLe := hXBoundImp (g * M) hScaledGapCostLe
    have hHeightAux13 : g * (M * subspaceHeightParameter L T) = g * M * subspaceHeightParameter L T := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hDimPos 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hDimPos 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hnCastNeZero : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have htAddOneNeZero : (t : ℝ) + 1 ≠ 0 := by positivity
  have hnAddRAddOneNeZero : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hRPowNeZero : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, firstSpanningIndex ≤ k ∧
      absoluteLogProjectiveHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, hFirstSpanningIndexLeGapIndex, hLogGapLower⟩ := hE
    have hOneLeK : 1 ≤ k := le_trans hOneLeMinIndex hFirstSpanningIndexLeGapIndex
    have hω := hGapBoundsWedgeHeight n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hLPrimeHeight hHeightOneNonneg T infiniteRowIndex finiteRowIndex hF' a b xs lam hSuccessiveMinima
          (absoluteLogProjectiveHeight x) S₀ hShiftNonneg hbLeHeightAddSZero hNegSchemeBound k hk hOneLeK hLogGapLower
      hGMulBound
    rw [hu₁] at hω
    rw [hs₁] at hLogGapLower
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * absoluteLogProjectiveHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * absoluteLogProjectiveHeight (wedge2 (initialFamily xs k hk.le)) ≤
        absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRPowNonneg
    have hHeightComparison3 : (C₇ n R d : ℝ) * heightDiscriminantBound K h₁ < absoluteLogProjectiveHeight x / ((n :
        ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have one_le_I_two : (C₇ n R d : ℝ) * heightDiscriminantBound K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d :
          ℝ) + 1) * subspaceHeightParameter L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have hScaledHeightLe := mul_le_mul_of_nonneg_right one_le_I_two
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have hHeightEstimate2 := hXBoundImp _ hRigidityCostLe
      linarith
    have hWedgeRelationsDetermineLine := hGapForcesRigidity n R d K hd L' h₁ hLPrimeHeight hHeightOneNonneg T
        infiniteRowIndex finiteRowIndex hF' a b xs lam hSuccessiveMinima k hk hOneLeK
      (by linarith)
    refine ⟨spanFirstVectors xs k, initial_span_rigid_of_wedge_span L hli hk hOneLeK ?_, ?_⟩
    · have e := wedge_kernel_space_smul_forms L hRowScalarsNe (wedge2 (initialFamily xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact hWedgeRelationsDetermineLine
    · have h1 : x' ∈ spanFirstVectors xs k := initial_span_mono xs hFirstSpanningIndexLeGapIndex hScaledPointInFirstSpan
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    exfalso
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have hqNonneg : 0 ≤ q := by
      rw [hq']
      exact div_nonneg hAffineHeightNonneg hq.le
    have hAllLaterGapsSmall : ∀ k (hk : k < n), firstSpanningIndex ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk hFirstSpanningIndexLeGapIndex
      have := hE k hk hFirstSpanningIndexLeGapIndex
      rwa [hs₁, ← hq'] at this
    have hsum := sum_log_le_of_successive_ratio_bound lam hMinimaPos hlm hOneLeMinIndex hMinIndexLeN (fun _ =>
        hLastNeededMinimumLeOne) hqNonneg hAllLaterGapsSmall
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = absoluteLogProjectiveHeight x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hqMulPairsLeHalfEps : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hMinkowskiEstimate := hMk n R d K hd L' h₁ hLPrimeHeight hHeightOneNonneg T infiniteRowIndex
        finiteRowIndex hF' a b xs lam hSuccessiveMinima
    rw [Real.log_prod (fun j _ => (hMinimaPos j).ne')] at hMinkowskiEstimate
    have hMinkowskiLower := (abs_le.mp hMinkowskiEstimate).1
    have hDegreeLogMinimaSumLe : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hqMulPairsLeHalfEps) (by linarith)
    have hV := rescaled_frame_log_sum_le L L' m hScaledFormEntry T infiniteRowIndex finiteRowIndex hScaledPointNe
        hScaledPointIntegral hm hLogMLeHeightOne hInfiniteDotNeZero hT''
    rw [← ha, ← hb, hd] at hV
    have hFieldDegreeNe : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (relativeMultiplicativeHeight x) = d * absoluteLogProjectiveHeight x := by
      have e : absoluteLogProjectiveHeight x = Real.log (relativeMultiplicativeHeight x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have hLhsPos : 0 < lhs L T infiniteRowIndex finiteRowIndex x' :=
        lhs_pos_of_nonvanishing L T infiniteRowIndex finiteRowIndex hScaledPointNe hInfiniteDotNeZero hT''
    have hLogLhsUpper : Real.log (lhs L T infiniteRowIndex finiteRowIndex x') ≤ -(n * (d * absoluteLogProjectiveHeight x)) - d * ε' := by
      have h1 := Real.log_le_log hLhsPos (hLhsScaleEq.symm ▸ hlhs)
      rw [Real.log_rpow hRelativeHeightPos, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * absoluteLogProjectiveHeight x) =
          -(n * (d * absoluteLogProjectiveHeight x)) - d * ε' := by
        rw [hε']
        ring
      linarith
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm2 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos w hScaledPointNe) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm2 v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') ≤ d * absoluteLogProjectiveHeight x + c := by
      have h1 : Real.log (relativeMultiplicativeHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') := by
        unfold relativeMultiplicativeHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infinite_norm_pos w hScaledPointNe) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeMultiplicativeHeight x') = d * absoluteLogProjectiveHeight x := by
        have e : absoluteLogProjectiveHeight x' = Real.log (relativeMultiplicativeHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hnMulWLe := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hScaledHeightLe2 : (C₃ n R d : ℝ) * heightDiscriminantBound K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceHeightParameter L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hsS h3
      have hScaledHeightLe : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceHeightParameter L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceHeightParameter L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hNCLe : (n : ℝ) * c ≤ d * ((n : ℝ) * pointScalingFactor d * subspaceHeightParameter L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hCLeDiscr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hScaledHeightLe : (n : ℝ) * pointScalingFactor d * subspaceHeightParameter L T ≤ d * ((n :
          ℝ) * pointScalingFactor d * subspaceHeightParameter L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hPlaceLogCostLe : (n : ℝ) * Real.log (placesNormProduct T) ≤ d * ((n : ℝ) * subspaceHeightParameter L T) := by
      have h1 : Real.log (placesNormProduct T) ≤ subspaceHeightParameter L T := by
        rw [hhh']
        linarith
      have one_le_I_two := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hScaledHeightLe : (n : ℝ) * subspaceHeightParameter L T ≤ d * ((n : ℝ) * subspaceHeightParameter L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hNDHeightLe : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * subspaceHeightParameter L T) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hHeightLeDiscr (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have hHalfEpsTermLe : (d : ℝ) * (ε' / 2) ≤ d * (subspaceHeightParameter L T * ((n : ℝ) * (pointScalingFactor d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * subspaceHeightParameter L T) +
          d * ((n : ℝ) * pointScalingFactor d * subspaceHeightParameter L T) + d * ((n : ℝ) * subspaceHeightParameter L T) +
          d * ((n : ℝ) * Cₛ n R d * subspaceHeightParameter L T) = d * (subspaceHeightParameter L T * ((n :
              ℝ) * (pointScalingFactor d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * absoluteLogProjectiveHeight x + c) = n * (d * absoluteLogProjectiveHeight x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left hHalfEpsTermLe (by linarith : (0 : ℝ) < d)
    have hH : absoluteLogProjectiveHeight x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (pointScalingFactor d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * subspaceHeightParameter L T := by
      have e : absoluteLogProjectiveHeight x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := hXBoundImp _ hSmallGapCostLe
    linarith

theorem bounded_normal_of_scaled_forms : SubspaceTheoremFromIngredients := by
  intro G C₃ C₇ Cₛ pointScalingFactor hMin hMk hGapForcesRigidity hRigidHeightForIntegralForms hSmallNormalExists
      hSc hSP hGapBoundsWedgeHeight n R d t hn K _ _ hd L T infiniteRowIndex finiteRowIndex hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, hScaleAux, hHeightProps, -⟩ := height_and_frame_norm_properties
  obtain ⟨hD, hPlaceLogNonneg, hListHeightNonneg, hOneLeHeightParameter⟩ := hHeightProps K n R L T
  have hhh' : subspaceHeightParameter L T = 1 + listHeight2 L + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hKappaEstimate : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (exceptionalSubspaceThreshold G C₃ C₇ Cₛ
      pointScalingFactor n R d t : ℝ) := by
    unfold exceptionalSubspaceThreshold
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + pointScalingFactor d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have hLogHeightNonneg4 : (0 : ℝ) ≤ subspaceHeightParameter L T := by linarith
  rcases exceptional_subspace_of_minima_gap G C₃ C₇ Cₛ pointScalingFactor hMin hMk hGapForcesRigidity hSc hSP
      hGapBoundsWedgeHeight n R d t hn K hd L T infiniteRowIndex finiteRowIndex hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hScaleAux K n R L r hr0
    have e1 : subspaceHeightParameter L T ≤ (exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor n R d t :
        ℝ) * subspaceHeightParameter L T := by
      have : (1 : ℝ) ≤ exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left hLogHeightNonneg4 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have hRowScalarsNe : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : IsDeterminedByWedgeRelations (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [wedge_kernel_space_smul_forms L hRowScalarsNe]; exact hU.2.2⟩
    have hHeightNonneg : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + listHeight2 L) := mul_nonneg hs (by linarith)
    have hScaledSubspaceHeightLe := hRigidHeightForIntegralForms n R K (fun r => (m r : K) • L r) _ hInt hHeightNonneg U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := hSmallNormalExists n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + listHeight2 L) ≤ Cₛ n R d * subspaceHeightParameter L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * subspaceHeightParameter L T := le_mul_of_one_le_right (by linarith) hOneLeHeightParameter
    have hHeightComparison3 : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + listHeight2 L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * subspaceHeightParameter L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have one_le_I_two := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + listHeight2 L) + n ≤ (Cₛ n R d + n) * subspaceHeightParameter L T) this
      linarith
    have hProductLe := mul_le_mul_of_nonneg_right (hK.trans hKappaEstimate) hLogHeightNonneg4
    linarith

end ArithBounds.SubspaceTheorem2
