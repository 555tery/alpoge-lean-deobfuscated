/- Reading edition
Combines conjugate minor nonvanishing, local determinant bounds, base change and global
logarithmic estimates to obtain the tangent height lower bound.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

namespace TangentHeightReductionFromPlaceBounds

theorem finite_preimage_of_finite_fibers {A B : Type} (below : A → B) (hNormConst3 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hNormConst3 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_le_sum_finite_place_minima {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (transferCost : FinitePlace F → ℝ) (P : Fin s → FinitePlace F) (m : Fin s → ℕ) {y : ℝ} (hy : 0 < y)
    (h : y ≤ ∏ a, (Real.exp (transferCost (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) :
    Real.log y ≤ ∑ a, (m a : ℝ) * (transferCost (P a) + Real.log (min (P a x₀) (P a (1 - x₀)))) := by
  have hBelowFind : ∀ a, 0 < min (P a x₀) (P a (1 - x₀)) := fun a =>
    lt_min (FinitePlace.pos_iff.2 hx0) (FinitePlace.pos_iff.2 (sub_ne_zero.2 hx1.symm))
  refine (Real.log_le_log hy h).trans_eq ?_
  rw [Real.log_prod fun a _ => (pow_pos (mul_pos (Real.exp_pos _) (hBelowFind a)) _).ne']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (hBelowFind a).ne', Real.log_exp]

theorem log_le_sum_infinite_place_minima {L : Type} [Field L] (W : InfinitePlace L) {s : ℕ} (c : ℝ) (z : Fin s → L)
    (hZNonneg3 : ∀ a, z a ≠ 0) (hLtOne : ∀ a, z a ≠ 1) {y : ℝ} (hy : 0 < y)
    (h : y ≤ c * ∏ a, min (W (z a)) (W (1 - z a))) :
    Real.log y ≤ Real.log c + ∑ a, Real.log (min (W (z a)) (W (1 - z a))) := by
  have hBelowFind : ∀ a, 0 < min (W (z a)) (W (1 - z a)) := fun a =>
    lt_min (InfinitePlace.pos_iff.2 (hZNonneg3 a)) (InfinitePlace.pos_iff.2 (sub_ne_zero.2 (hLtOne a).symm))
  have hProdPos : 0 < ∏ a, min (W (z a)) (W (1 - z a)) := Finset.prod_pos fun a _ => hBelowFind a
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    linarith
  rw [← Real.log_prod fun a _ => (hBelowFind a).ne', ← Real.log_mul hc hProdPos.ne']
  exact Real.log_le_log hy h

theorem log_factorial_mul_degree_power (d s : ℕ) : Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) =
    Real.log s.factorial + (d * s : ℝ) * Real.log (4 * d * 4 ^ d) := by
  have hPowNe : (4 * d * 4 ^ d : ℝ) ^ (d * s) ≠ 0 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · positivity
  rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)) hPowNe, Real.log_pow]
  push_cast
  ring

end TangentHeightReductionFromPlaceBounds

theorem tangent_height_reduction_from_place_bounds : TangentHeightReductionFromPlaceBounds := by
  intro hLocalCriterion hOver hVectorCard hTruncSupport hNormAux hWeightStep hBelowInput hDeltaBound k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1 hLin hLocal hsym
  have hyp : AdaptedTangentData k d s e x₀ v x V := ⟨hd, hx0, hx1, hLin, hLocal, hsym⟩
  have hExistsGamma : ∀ b, ∃ γ, IsRootInvariantTangentLift (lmulCharpolyCoeffs k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := hLocal (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have hSLeD : s ≤ d := by simpa using hLin.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hLocalCriterion k F d s x₀ v hd hLin hExistsGamma
  have hDetScale : ∀ C : Matrix (Fin s) (Fin s) k,
      conjugateResidueMinor x₀ ψ (C * v) = algebraMap k L C.det * conjugateResidueMinor x₀ ψ v := hC
  obtain ⟨S, transferCost, hS, hsum, hSumBound⟩ := hVectorCard k F d x₀ hd hx0 hx1
  have hTransfer : ResidueRatioCostBound k d x₀ transferCost := hSumBound
  choose below m hSizeEq2 hNormConst3 using fun a : Fin s => (hOver F L (ψ a).toRingHom).1
  have hBelowPow : ∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W := hSizeEq2
  obtain ⟨β, hβ⟩ : ∃ β : FinitePlace L → ℝ, ∀ W, β W =
      -∑ a, (m a W : ℝ) * (transferCost (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : InfinitePlace L → ℝ, ∀ W, β' W =
      -Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) -
        ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := ⟨_, fun _ => rfl⟩
  have hfin : (Function.support β).Finite := by
    have hT : ((S : Set (FinitePlace F)) ∪ Function.mulSupport (fun P : FinitePlace F => P x₀) ∪
        Function.mulSupport (fun P : FinitePlace F => P (1 - x₀))).Finite :=
      (S.finite_toSet.union (FinitePlace.hasFiniteMulSupport hx0)).union
        (FinitePlace.hasFiniteMulSupport (sub_ne_zero.2 hx1.symm))
    refine (Set.finite_iUnion fun a => TangentHeightReductionFromPlaceBounds.finite_preimage_of_finite_fibers (below a)
      (fun w => (hNormConst3 a w).imp fun _ h => h.1) hT).subset ?_
    intro W hW
    rw [Function.mem_support] at hW
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_contra hno
    push Not at hno
    refine hW ?_
    rw [hβ, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h := hno a
    simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, not_or, not_not] at h
    obtain ⟨⟨hMem, h0⟩, h1⟩ := h
    rw [hS _ hMem, h0, h1, min_self, Real.log_one]
    simp
  refine hWeightStep k L (Fin s) ι x V (conjugateResidueMinor x₀ ψ v) β β' _ hM hfin (fun C hCDetNe => ?_) ?_
  · have hProdNe : algebraMap k L C.det * conjugateResidueMinor x₀ ψ v ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hCDetNe) hM
    refine ⟨fun w W hW hMemW9 => ?_, fun W hMemW9 => ?_⟩
    · have h := hTruncSupport k F L ι d s e x₀ v x V ψ transferCost W w (fun a => below a W) (fun a => m a W) C hyp hTransfer hW
        (fun a z => (hBelowPow a W).2 z) hMemW9
      rw [hDetScale] at h
      rw [hβ]
      exact neg_le_neg (TangentHeightReductionFromPlaceBounds.log_le_sum_finite_place_minima x₀ hx0 hx1 transferCost _ _ (FinitePlace.pos_iff.2 hProdNe) h)
    · have h := hNormAux k F L ι d s e x₀ v x V ψ W C hyp hMemW9
      rw [hDetScale] at h
      have h' := TangentHeightReductionFromPlaceBounds.log_le_sum_infinite_place_minima W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1))) (InfinitePlace.pos_iff.2 hProdNe) h
      rw [hβ']
      linarith
  · have hBelow := hBelowInput k F L s x₀ ψ transferCost S _ below m hx0 hx1 hS hsum hBelowPow hNormConst3
    have hBetaSum : ∑ᶠ W, β W = -∑ᶠ W, ∑ a, (m a W : ℝ) *
        (transferCost (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) := by
      simp_rw [hβ]
      exact finsum_neg_distrib _
    have hMultSum : (∑ W : InfinitePlace L, (W.mult : ℝ)) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hinf : ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W =
        -(finrank ℚ L * Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s))) -
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hMultSum]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := hDeltaBound d s hSLeD
    have key : (s * symmetricTowerExcess x₀ - factorialBound d : ℝ) ≤
        -(s * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [TangentHeightReductionFromPlaceBounds.log_factorial_mul_degree_power, symmetricTowerExcess]
      nlinarith
    rw [hB] at hBelow
    rw [hBetaSum, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end ArithmeticCore.UniformExplicitBoundsForm
