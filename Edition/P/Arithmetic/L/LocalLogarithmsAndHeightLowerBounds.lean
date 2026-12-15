/- Reading edition
Combines local logarithmic product estimates and factorial bounds to derive a height lower
bound, and controls sums of logarithmic norms over exceptional finite places.
-/

import P.Arithmetic.P.PlaceSumsAndProductFormula

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One ArithmeticCore.NumberFields
open StatementData (ht logarithmicRadical2)

namespace TangentHeightReductionFromPlaceBounds2

theorem finite_preimage_of_finite_fibers {A B : Type} (below : A → B)
    (hNormConst3 : ∀ v, ∃ t : Finset A, ∀ W, W ∈ t ↔ below W = v)
    {T : Set B} (hT : T.Finite) : (below ⁻¹' T).Finite := by
  refine hT.preimage' fun v _ => ?_
  obtain ⟨t, ht⟩ := hNormConst3 v
  exact t.finite_toSet.subset fun W hW => (ht W).2 (Set.mem_singleton_iff.1 hW)

theorem log_le_sum_finite_place_minima {F : Type} [Field F] [NumberField F] {s : ℕ} (x₀ : F) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1)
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

end TangentHeightReductionFromPlaceBounds2

theorem tangent_height_reduction_from_place_bounds : TangentHeightReductionFromPlaceBounds2 := by
  intro hLocalCriterion2 hOver5 hVectorCard truncatedSupportFiber hNormAux4 hWeightStep hBelowInput hDeltaBound8 k F ι _ _ _ _ _ d s e x₀ v x V hd hx0 hx1
      hLinearCoeff2 hLocal9 hsym
  have hyp : AdaptedTangentData k d s e x₀ v x V := ⟨hd, hx0, hx1, hLinearCoeff2, hLocal9, hsym⟩
  have hExistsGamma : ∀ b, ∃ γ, IsRootInvariantTangentLift2 (lmulCharpolyCoeffs k d x₀) (v b) γ := fun b => by
    obtain ⟨γ, hγ⟩ := hLocal9 (Pi.single b 1)
    refine ⟨γ, ?_⟩
    convert hγ using 1
    ext l
    simp [Pi.single_apply]
  have hSLeD : s ≤ d := by simpa using hLinearCoeff2.fintype_card_le_finrank
  obtain ⟨L, _, _, _, ψ, hM, hC⟩ := hLocalCriterion2 k F d s x₀ v hd hLinearCoeff2 hExistsGamma
  have hDetScale : ∀ C : Matrix (Fin s) (Fin s) k,
      conjugateResidueMinor x₀ ψ (C * v) = algebraMap k L C.det * conjugateResidueMinor x₀ ψ v := hC
  obtain ⟨S, transferCost, hS, hsum, hSumBound⟩ := hVectorCard k F d x₀ hd hx0 hx1
  have hTransfer : ResidueRatioCostBound k d x₀ transferCost := hSumBound
  choose below m hSizeEq2 hNormConst3 using fun a : Fin s => (hOver5 F L (ψ a).toRingHom).1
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
    refine (Set.finite_iUnion fun a => TangentHeightReductionFromPlaceBounds2.finite_preimage_of_finite_fibers (below a)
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
  · have hNonzero : algebraMap k L C.det * conjugateResidueMinor x₀ ψ v ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).2 hCDetNe) hM
    refine ⟨fun w W hW hM4 => ?_, fun W hM4 => ?_⟩
    · have h := truncatedSupportFiber k F L ι d s e x₀ v x V ψ transferCost W w (fun a => below a W)
          (fun a => m a W) C hyp hTransfer hW
        (fun a z => (hBelowPow a W).2 z) hM4
      rw [hDetScale] at h
      rw [hβ]
      exact neg_le_neg (TangentHeightReductionFromPlaceBounds2.log_le_sum_finite_place_minima x₀ hx0 hx1 transferCost _ _ (FinitePlace.pos_iff.2 hNonzero) h)
    · have h := hNormAux4 k F L ι d s e x₀ v x V ψ W C hyp hM4
      rw [hDetScale] at h
      have h' := TangentHeightReductionFromPlaceBounds2.log_le_sum_infinite_place_minima W _ (fun a => ψ a x₀) (fun a => (map_ne_zero _).2 hx0)
        (fun a h1 => hx1 ((ψ a).toRingHom.injective (by simpa using h1)))
            (InfinitePlace.pos_iff.2 hNonzero) h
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
          ∑ W : InfinitePlace L, (W.mult : ℝ) * ∑ a,
              Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) := by
      simp only [hβ', mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hMultSum]
    have hF : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
    have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
    have hB : finrank ℚ F * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3) / (finrank ℚ F : ℝ) =
        logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 := mul_div_cancel_left₀ _ hF.ne'
    have hc := hDeltaBound8 d s hSLeD
    have key : (s * symmetricTowerExcess x₀ - factorialBound d : ℝ) ≤
        -(s * (logarithmicRadical2 x₀ + logRootDiscriminant F + 10 * (d + 1) ^ 3 + 2 - ht x₀)) -
          Real.log (s.factorial * (4 * d * 4 ^ d : ℝ) ^ (d * s)) := by
      rw [TangentHeightReductionFromPlaceBounds2.log_factorial_mul_degree_power, symmetricTowerExcess]
      nlinarith
    rw [hB] at hBelow
    rw [hBetaSum, hinf]
    nlinarith [mul_le_mul_of_nonneg_left key hL.le]

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One

namespace InvariantSizeConstantBound

theorem log_degree_factor_le_five_mul {d : ℕ} (hd : 1 ≤ d) : Real.log (4 * d * 4 ^ d) ≤ 5 * d := by
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    linarith [Real.log_two_lt_d9]
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  have := Real.log_le_self (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hLog4Bound : (d : ℝ) * Real.log 4 ≤ d * 2 := mul_le_mul_of_nonneg_left h4 hdPos.le
  linarith

theorem log_degree_factor_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ Real.log (4 * d * 4 ^ d) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  exact Real.log_nonneg (by nlinarith)

theorem degree_error_le_factorial_sixth_pow {d : ℕ} : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial ≤
    (d + 3).factorial ^ 6 := by
  have hSixLeFact : 6 ≤ (d + 3).factorial := by
    have := Nat.factorial_le (show 3 ≤ d + 3 by omega)
    rwa [show Nat.factorial 3 = 6 by rfl] at this
  have hDLeFact : d + 1 ≤ (d + 3).factorial := (by omega : d + 1 ≤ d + 3).trans (Nat.self_le_factorial _)
  have hfN : d.factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  generalize (d + 3).factorial = N at hSixLeFact hDLeFact hfN ⊢
  have hCubeLe : (d + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hDLeFact 3
  have hSqLe : d ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hPolyLe : 2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2 ≤ 17 * N ^ 3 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hMulLe : d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) ≤ N * (17 * N ^ 3) :=
    Nat.mul_le_mul (by omega) hPolyLe
  have hNLePow4 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have h18Pow4Le : 18 * N ^ 4 ≤ N ^ 6 := by
    calc 18 * N ^ 4 ≤ (N * N) * N ^ 4 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = N ^ 6 := by ring
  have e : N * (17 * N ^ 3) = 17 * N ^ 4 := by ring
  omega

end InvariantSizeConstantBound

open InvariantSizeConstantBound in
theorem log_error_le_invariant_size : InvariantSizeConstantBound := by
  intro d s hs
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : s = 0 := by omega
    simp [factorialBound]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (s : ℝ) ≤ d := by exact_mod_cast hs
  have hK := log_degree_factor_le_five_mul hd
  have hK0 := log_degree_factor_nonneg hd
  have hA : 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) ≤
      2 + 10 * ((d : ℝ) + 1) ^ 3 + 5 * d ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ d)
    nlinarith
  have hExprNonneg : 0 ≤ 2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d) :=
    add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg d) hK0)
  have a1 := mul_le_mul hs' hA hExprNonneg (by linarith)
  have hfac : Real.log s.factorial ≤ d.factorial := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    exact_mod_cast Nat.factorial_le hs
  have key : ((d * (2 + 10 * (d + 1) ^ 3 + 5 * d ^ 2) + d.factorial : ℕ) : ℝ) ≤
      (factorialBound d : ℝ) := by
    unfold factorialBound
    exact_mod_cast degree_error_le_factorial_sixth_pow
  push_cast at key
  linarith

end ArithmeticCore.UniformExplicitBoundsForm

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module IsDedekindDomain
open StatementData (logarithmicRadical2)

variable {F : Type} [Field F] [NumberField F]

private theorem place_eq_one_iff_valuation_eq_one (P : FinitePlace F) (x : F) :
    P x = 1 ↔ P.maximalIdeal.valuation F x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _).ne'

private theorem exceptional_place_iff_valuation (P : FinitePlace F) (x₀ : F) :
    ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1) ↔
      (P.maximalIdeal.valuation F x₀ ≠ 1 ∨ P.maximalIdeal.valuation F (x₀ - 1) ≠ 1) := by
  rw [place_eq_one_iff_valuation_eq_one, place_eq_one_iff_valuation_eq_one, Valuation.map_sub_swap]
  tauto

private theorem finite_exceptional_valuations {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}.Finite := by
  have h1 : (1 - x₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  have hfin := (FinitePlace.hasFiniteMulSupport hx0).union (FinitePlace.hasFiniteMulSupport h1)
  refine (hfin.preimage (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)).subset fun v hWitness => ?_
  have := (exceptional_place_iff_valuation (FinitePlace.mk v) x₀).2 (by rwa [FinitePlace.maximalIdeal_mk])
  simp only [Set.mem_preimage, Set.mem_union, Function.mem_mulSupport]
  tauto

private theorem sum_log_norm_le_degree_mul_radical {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (T : Finset (FinitePlace F)) :
    ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
      Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * logarithmicRadical2 x₀ := by
  classical
  have hS := finite_exceptional_valuations hx0 hx1
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have e : (finrank ℚ F : ℝ) * logarithmicRadical2 x₀ = ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x₀ ≠ 1 ∨ v.valuation F (x₀ - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [StatementData.logarithmicRadical2, mul_div_cancel₀ _ hd]
    rfl
  rw [e, finsum_mem_eq_finite_toFinset_sum _ hS]
  calc _ = ∑ v ∈ (T.filter fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)).image FinitePlace.maximalIdeal,
        Real.log (Ideal.absNorm v.asIdeal) :=
        (Finset.sum_image fun a _ b _ h => FinitePlace.maximalIdeal_injective h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => ?_) fun v _ _ =>
        Real.log_natCast_nonneg _
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hWitness
  rw [Set.Finite.mem_toFinset]
  exact (exceptional_place_iff_valuation P x₀).1 (Finset.mem_filter.1 hP).2

theorem finite_place_bound_of_radical_bound : CoprimeCostFromDiscriminant := by
  intro hR k F _ _ _ _ _ d x₀ e s hx0 hx1 he
  classical
  set T := s.filter (fun P => P (d.factorial : F) = 1)
  have hT : ∀ P ∈ T, P (d.factorial : F) = 1 := fun P hP => (Finset.mem_filter.1 hP).2
  clear_value T
  have h1 := hR k F T e fun P _ => he P
  have h2 := sum_log_norm_le_degree_mul_radical hx0 hx1 T
  have h3 : ∑ P ∈ T, placeCostExponent d x₀ e P = ∑ P ∈ T,
      ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) +
      ∑ P ∈ T.filter (fun P => ¬ (P x₀ = 1 ∧ P (1 - x₀) = 1)),
        Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP => ?_
    unfold placeCostExponent
    split_ifs with hd hc <;> first | exact absurd (hT P hP) hd | ring
  rw [h3]
  linarith

end ArithmeticCore.UniformExplicitBoundsForm

end
