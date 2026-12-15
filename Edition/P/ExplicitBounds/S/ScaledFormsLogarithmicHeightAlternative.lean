/- Reading edition
Combines integral scaling and auxiliary bounds to obtain a vanishing alternative,
membership in a rigid subspace, or a logarithmic estimate involving affine height and
finite place norms.
-/

import P.ExplicitBounds.S.SubspaceTheoremAssemblyStatements
import P.ExplicitBounds.L.LogarithmicBoundsForIntegralRowScaling
import P.ExplicitBounds.V.VectorHeightAndFrameNormProperties
import P.ExplicitBounds.L.LocalShiftsAndFrameLogBounds
import P.ExplicitBounds.W.WedgeRigidityAndInitialSpans
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem local_sum_eq_neg_log_lhs_div_degree {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    frameProximitySum L T matrixIndex2 hSmulFixed5 x = -Real.log (lhs L T matrixIndex2 hSmulFixed5 x) / (Module.finrank ℚ K : ℝ) := by
  rw [log_lhs_eq_sum_log_ratios L T matrixIndex2 hSmulFixed5 hx hI hT]
  unfold frameProximitySum
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm2 w x / w (L (matrixIndex2 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (infinite_norm_pos w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm2 v x / v (L (hSmulFixed5 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
    intro v hWitness
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (finite_norm_pos v hx).ne' (FinitePlace.pos_iff.mpr (hT v hWitness i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem scaled_forms_height_alternative (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (exponentFn : ℕ → ℕ) (hMin : SuccessiveMinimaExist2) (hMk : SecondMinkowskiBound C₃) (hSmallSolutions : LargeGapForcesRigidWedge C₇)
    (hSP : IntegralRescalingWithNormBounds exponentFn) (hWitness22 : WedgeHeightBound G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : HasIntegralHouseBound (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight2 L)))
    (hLogLe21 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight2 L)) (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R)
    (hF : PlacewiseLinearIndependent L T matrixIndex2 hSmulFixed5) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn n R d t : ℝ) * hhNonneg2 L < absoluteLogProjectiveHeight x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), IsDeterminedByWedgeRelations L U ∧ x ∈ U) ∨
      frameProximitySum L T matrixIndex2 hSmulFixed5 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x +
        (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, hLAux, hHeightRelations, -, -, -, hSpec25, hExpansion⟩ := height_and_frame_norm_properties
  by_cases hD0 : (∃ w i, L (matrixIndex2 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (hSmulFixed5 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hWitness, i, h0⟩
    · exact ⟨matrixIndex2 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨hSmulFixed5 v i, (hF.2 v hWitness).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hnPos : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (matrixIndex2 w₀ ⟨0, hnPos⟩)
  have hdPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, hHeightAuxBound, hBoundSpec3, -⟩ := hSpec25 K n R L T
  obtain ⟨hPolyRel, hAffineHeightNonneg⟩ := hHeightRelations K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hOneLeRReal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = hhNonneg2 L := ⟨_, rfl⟩
  have hHeightExpansion : H = 1 + listHeight2 L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have hOneLeH : 1 ≤ H := by
    rw [hHeightExpansion]
    linarith
  rw [← hH] at hA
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
  have hHeightOneBound : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hHeightExpansion]; linarith) (Nat.cast_nonneg _)
  have hLogMLeHeightOne : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact hLogLe21 r
  have hMCastNeZero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hScaleLinearIndependent : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hMCastNeZero _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : PlacewiseLinearIndependent L' T matrixIndex2 hSmulFixed5 := ⟨fun w => hScaleLinearIndependent _ (hF.1 w),
      fun v hWitness => hScaleLinearIndependent _ (hF.2 v hWitness)⟩
  obtain ⟨μ, hμ, hMuAux, hMuBound, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (exponentFn d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcLeDegreeMulHeight : c ≤ (exponentFn d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hHeightExpansion]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at hMuBound
  rw [← hx', ← hc] at hμf
  have hXPrimeNeZero : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hXPrimeIntegral : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hMuAux j
  have hScaledDotProduct : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (matrixIndex2 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hScaledDotProduct]
    exact mul_ne_zero (mul_ne_zero (hMCastNeZero _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (hSmulFixed5 v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hScaledDotProduct]
    exact mul_ne_zero (mul_ne_zero (hMCastNeZero _) hμ) (hT v hWitness i)
  have hInfiniteDotNeZero : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x' ≠ 0 := fun v hWitness i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hWitness i)
  have hgx' : absoluteLogProjectiveHeight x' = absoluteLogProjectiveHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhsScaleEq : lhs L T matrixIndex2 hSmulFixed5 x' = lhs L T matrixIndex2 hSmulFixed5 x := by
    rw [hx']
    exact hLAux K n R L T matrixIndex2 hSmulFixed5 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have hXPrimeMem : x' ∈ locallyAdmissibleVectors (LocalFormMatrices.ofLinearForms L' T matrixIndex2 hSmulFixed5) a := by
    rw [ha]
    exact mem_local_shift_point_of_integral L' T matrixIndex2 hSmulFixed5 (fun r j => (hLPrimeHeight r j).1) hXPrimeIntegral hT'
  have hXPrimeValueOne : weightedInfiniteNorm (LocalFormMatrices.ofLinearForms L' T matrixIndex2 hSmulFixed5) b x' = 1 := by
    rw [hb]
    exact weighted_sup_eq_one_of_log_values L' T matrixIndex2 hSmulFixed5 hnPos hI'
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
      have h2 := hMuBound w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm2 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (absoluteLogProjectiveHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hSZeroEq⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hSZeroNonneg : 0 ≤ S₀ := by
    rw [hSZeroEq]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ absoluteLogProjectiveHeight x + S₀ := by
    rw [hB, hSZeroEq]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hOneLeRReal
    linarith
  have hbLeHeightAddSZero : ∀ w i, b w i ≤ absoluteLogProjectiveHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hNegSchemeBound : -logVolume (LocalFormMatrices.ofLinearForms L' T matrixIndex2 hSmulFixed5) a b ≤ d *
      (R * absoluteLogProjectiveHeight x + S₀) := by
    have h1 := neg_frame_log_sum_le L' T matrixIndex2 hSmulFixed5 hF' (fun r j => (hLPrimeHeight r j).1) hXPrimeIntegral hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * absoluteLogProjectiveHeight x + S₀) := by
          rw [hB, hSZeroEq]
          ring
  obtain ⟨xs, lam, hMinima⟩ := hMin n R K L' T matrixIndex2 hSmulFixed5 hF' a b
  obtain ⟨hLamPos, hlm⟩ := hExpansion K n R L' T matrixIndex2 hSmulFixed5 hF' a b xs lam hMinima
  have hli : LinearIndependent K xs := hMinima.1
  have htop : spanFirstVectors xs n = ⊤ := initial_span_eq_top hli
  obtain ⟨minIndex, hXPrimeMemFamily, hMinIndexMinimal⟩ : ∃ minIndex, x' ∈ spanFirstVectors xs minIndex ∧
      ∀ k < minIndex, x' ∉ spanFirstVectors xs k := by
    classical
    have hex : ∃ k, x' ∈ spanFirstVectors xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hOneLeMinIndex : 1 ≤ minIndex := by
    rcases Nat.eq_zero_or_pos minIndex with h0 | h0
    · rw [h0, initial_span_zero, Submodule.mem_bot] at hXPrimeMemFamily
      exact absurd hXPrimeMemFamily hXPrimeNeZero
    · exact h0
  have hMinIndexLeN : minIndex ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact hMinIndexMinimal n hcon (by rw [htop]; exact Submodule.mem_top)
  have hPrevLamLeOne : lam ⟨minIndex - 1, by omega⟩ ≤ 1 := by
    have h1 := (hMinima.2 ⟨minIndex - 1, by omega⟩).2.2 x' hXPrimeMem (hMinIndexMinimal (minIndex - 1) (by omega))
    rwa [hXPrimeValueOne] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + exponentFn d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hConstantCastEq : (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold exceptionalSubspaceThreshold
    push_cast
    ring
  obtain ⟨hMPos, hMBound, hMemSpan, hSpanProp, hZAuxBound⟩ := explicit_size_factor_bounds (C₃ n R d) (C₇ n R d) (Cₛ n R d) (exponentFn d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hMemSpan hSpanProp hZAuxBound
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRPowNonneg : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have hFactorNonneg : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have hHNonneg : (0 : ℝ) ≤ H := by linarith
  have hXBoundImp : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hConstantCastEq]; linarith) hHNonneg
  have hsS : heightDiscriminantBound K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : heightDiscriminantBound K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have hLogDiscLe : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHeightExpansion]
      linarith
    rw [e]
    linarith
  have hHeightAddSZeroLeMH : heightDiscriminantBound K h₁ + S₀ ≤ M * H := by
    have e : heightDiscriminantBound K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have one_le_I_two : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + exponentFn d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) hOneLeH
      linarith
    have hCoeffLe8 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + exponentFn d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right hMBound hHNonneg
    have hLogDiscLe : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHeightExpansion]
      linarith
    have hExpandEq2 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + exponentFn d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + exponentFn d * H) := by
      ring
    rw [e, hSZeroEq]
    linarith
  have hGMulBound : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (heightDiscriminantBound K h₁ + S₀) ≤ absoluteLogProjectiveHeight x := by
    rw [← hg]
    have one_le_I_two : g * (heightDiscriminantBound K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left hHeightAddSZeroLeMH hg0
    have hCoeffLe8 := hXBoundImp (g * M) hMemSpan
    have hLogDiscLe : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hnPos 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hnPos 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hnCastNeZero : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have htAddOneNeZero : (t : ℝ) + 1 ≠ 0 := by positivity
  have hnAddRAddOneNeZero : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hRPowNeZero : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, minIndex ≤ k ∧
      Real.log (placesNormProduct T) / d + absoluteLogProjectiveHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, hkLe5, hKGap⟩ := hE
    have hOneLeK : 1 ≤ k := le_trans hOneLeMinIndex hkLe5
    have hω := hWitness22 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hLPrimeHeight hHeightOneNonneg T matrixIndex2 hSmulFixed5 hF' a b xs lam hMinima
          (absoluteLogProjectiveHeight x) S₀ hSZeroNonneg hbLeHeightAddSZero hNegSchemeBound k hk hOneLeK hKGap
      hGMulBound
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * absoluteLogProjectiveHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * absoluteLogProjectiveHeight (wedge2 (initialFamily xs k hk.le)) ≤
        absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRPowNonneg
    have hCSevenHeightLt : (C₇ n R d : ℝ) * heightDiscriminantBound K h₁ < absoluteLogProjectiveHeight x / ((n :
        ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have one_le_I_two : (C₇ n R d : ℝ) * heightDiscriminantBound K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have hCoeffLe8 := mul_le_mul_of_nonneg_right one_le_I_two
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have hExpandEq2 := hXBoundImp _ hSpanProp
      linarith
    rw [hs₁] at hKGap
    have hN1 : 0 ≤ Real.log (placesNormProduct T) / d := div_nonneg hHeightAuxBound (by linarith)
    have hGenusAtK := hSmallSolutions n R d K hd L' h₁ hLPrimeHeight hHeightOneNonneg T matrixIndex2 hSmulFixed5
        hF' a b xs lam hMinima k hk hOneLeK
      (by linarith)
    refine ⟨spanFirstVectors xs k, initial_span_rigid_of_wedge_span L hli hk hOneLeK ?_, ?_⟩
    · have e := wedge_kernel_space_smul_forms L hMCastNeZero (wedge2 (initialFamily xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact hGenusAtK
    · have h1 : x' ∈ spanFirstVectors xs k := initial_span_mono xs hkLe5 hXPrimeMemFamily
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = absoluteLogProjectiveHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (placesNormProduct T) / d := ⟨_, rfl⟩
    have hdCastNeZero : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hqNonneg : 0 ≤ q := by
      rw [hq']
      exact div_nonneg hAffineHeightNonneg hq.le
    have hNuNonneg : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg hHeightAuxBound (by linarith)
    have hLogLamRatioLt : ∀ k (hk : k < n), minIndex ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk hkLe5
      have := hE k hk hkLe5
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := sum_log_le_of_successive_ratio_bound lam hLamPos hlm hOneLeMinIndex hMinIndexLeN (fun _ => hPrevLamLeOne)
      (add_nonneg hNuNonneg hqNonneg) hLogLamRatioLt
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
    have hdMulNuEqLog : (d : ℝ) * ν = Real.log (placesNormProduct T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have hdMulSumLogLamLe : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (placesNormProduct T) + d * (ε' / 2) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have hCoeffLe8 := mul_le_mul_of_nonneg_left hqMulPairsLeHalfEps (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [hdMulNuEqLog] at e
      linarith
    have hMinimaEstimate := hMk n R d K hd L' h₁ hLPrimeHeight hHeightOneNonneg T matrixIndex2 hSmulFixed5 hF' a b xs lam hMinima
    rw [Real.log_prod (fun j _ => (hLamPos j).ne')] at hMinimaEstimate
    have hAbsLowerBound := (abs_le.mp hMinimaEstimate).1
    have hV := sum_log_scaled_forms_le_log_lhs_add L L' m hScaledFormEntry (fun r j =>
        (hLPrimeHeight r j).1) T matrixIndex2 hSmulFixed5 hXPrimeNeZero hXPrimeIntegral hm
      hLogMLeHeightOne hInfiniteDotNeZero hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm2 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos w hXPrimeNeZero) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm2 v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') ≤ d * absoluteLogProjectiveHeight x + c := by
      have h1 : Real.log (relativeMultiplicativeHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') := by
        unfold relativeMultiplicativeHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (infinite_norm_pos w hXPrimeNeZero) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeMultiplicativeHeight x') = d * absoluteLogProjectiveHeight x := by
        have e : absoluteLogProjectiveHeight x' = Real.log (relativeMultiplicativeHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm2 v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have hnMulWLe := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hCThreeHeightBound : (C₃ n R d : ℝ) * heightDiscriminantBound K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hsS h3
      have hCoeffLe8 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hnMulCBound : (n : ℝ) * c ≤ d * ((n : ℝ) * exponentFn d * H) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hcLeDegreeMulHeight (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have hCoeffLe8 : (n : ℝ) * exponentFn d * H ≤ d * ((n : ℝ) * exponentFn d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hnMulDHeightBound : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have one_le_I_two := mul_le_mul_of_nonneg_left hHeightOneBound (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, hZEq⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (exponentFn d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have hTwiceMulZHLeHeight : 2 * ((t : ℝ) + 1) * Z * H ≤ absoluteLogProjectiveHeight x := by
      have := hXBoundImp _ hZAuxBound
      rw [hZEq]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have hdMulZBound := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have hCombinedHeightBound : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * exponentFn d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [hZEq]
      linarith
    have hNegLogLhsBound : -Real.log (lhs L T matrixIndex2 hSmulFixed5 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x) + (n.choose 2 : ℝ) * Real.log (placesNormProduct T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * absoluteLogProjectiveHeight x) =
          n * (d * absoluteLogProjectiveHeight x) + d * ε' := by
        rw [hε']
        ring
      rw [← hLhsScaleEq, e]
      linarith
    rw [local_sum_eq_neg_log_lhs_div_degree L T matrixIndex2 hSmulFixed5 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (placesNormProduct T) / d) * d = (n.choose 2 : ℝ) * Real.log (placesNormProduct
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ hdCastNeZero]
    rw [add_mul, e]
    linarith

theorem height_alternative_of_balance_and_size : SubspaceExponentStatement := by
  intro G C₃ C₇ Cₛ exponentFn hMin hMk hSmallSolutions hBalance hAuxEstimate hSc hSP hWitness22 n R d t hn K
      _ _ hd L x hx hno hA T matrixIndex2 hSmulFixed5
    hF
  obtain ⟨-, -, -, -, -, hHeightAuxProp, hSpec25, -⟩ := height_and_frame_norm_properties
  obtain ⟨-, -, hBoundSpec3, -⟩ := hSpec25 K n R L T
  obtain ⟨m, hm, hInt, hLogLe21⟩ := hSc n R d K hd L
  have hB : ((rigidExponentConstant n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold rigidExponentConstant
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases scaled_forms_height_alternative G C₃ C₇ Cₛ exponentFn hMin hMk hSmallSolutions hSP hWitness22 hn hd
      L m hm hInt hLogLe21 T matrixIndex2
    hSmulFixed5 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := hHeightAuxProp K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight2 L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := hAuxEstimate n K U hU.2.1
    have hBalanceAtU := hBalance n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight2 L + n ≤ ((n : ℝ) + 1) * (1 + listHeight2 L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end ArithBounds.SubspaceTheorem2
