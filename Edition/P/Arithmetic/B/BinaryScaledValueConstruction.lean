/- Reading edition
Combines Taylor jet closure, scaled value realization and small multiplier constructions
to produce bounded integral coordinates satisfying the enlarged binary system.
-/

import P.Arithmetic.B.BinaryPeriodReductionStatements
import P.Arithmetic.W.WeightedScalingAndLogHouseBounds
import P.Arithmetic.A.ArchimedeanSmallCombination

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module

namespace BinaryValuesReduction

variable {F : Type} [Field F] [NumberField F]

theorem log_root_discriminant_nonneg2 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem two_not_isUnit : ¬ IsUnit ((2 : ℤ) : 𝓞 F) := by
  intro hu
  have h := hu.map (Algebra.norm ℤ (S := 𝓞 F))
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) 2, Algebra.norm_algebraMap] at h
  have hr : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
  rw [isUnit_pow_iff hr.ne', Int.isUnit_iff] at h
  omega

theorem house_add_natCast_mul_le (z w : 𝓞 F) (j : ℕ) :
    house (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) ≤ house (z : F) + j * house (w : F) := by
  have e : (((z + (j : 𝓞 F) * w : 𝓞 F)) : F) = (z : F) + j • (w : F) := by
    push_cast
    rw [nsmul_eq_mul]
  rw [e]
  unfold house
  rw [map_add, map_nsmul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl norm_nsmul_le)

end BinaryValuesReduction

open BinaryValuesReduction ValuesReduction in
theorem binary_values_reduction : BinaryValuesReduction := by
  intro hFlat10 hFiber hInvariant hCardIter F _ _ ι κ Φ Ψ _ n k c H x hn hk hΦ hx
  classical
  obtain ⟨hw, hFrameEstimate, hinf, hnorm⟩ := hx
  obtain ⟨-, hE, hwl⟩ := c.size
  obtain ⟨hDeg2_2, hFortyLe, -, -, -⟩ := H.small
  obtain ⟨hDeltaMap, -, -, hy'⟩ := H.flat
  have hDiscNeZero : H.Δ ≠ 0 := H.ne.1
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdNonneg : (0 : ℝ) < finrank ℚ F := by linarith
  have hLogDegree : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hOneLeFinrank
  have hConstBound3 : 0 ≤ logRootDiscriminant F := log_root_discriminant_nonneg2
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
  have hLogFinrankBound : 40 * (1 + Real.log (finrank ℚ F)) ≤ taylorJetHeightBound n F := by
    unfold taylorJetHeightBound
    have h1 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by nlinarith
    have h2 : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by linarith
    have h3 : (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F ≤
        (n : ℝ) ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F) := by
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F)
      linarith
    linarith
  have hθ : 320 * (1 + Real.log (finrank ℚ F)) ≤ c.θ := by linarith
  have hTheta : 0 ≤ c.θ := by linarith
  have hThetaLower5 : 32 * (logHouse H.Δ + Real.log (3 * idealApproximationConstant F)) ≤ c.θ := by linarith
  have hK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hKLower : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hK 4
    norm_num at this
    linarith
  have hCubeLeFourth3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hMulThetaLe : 81 * c.θ ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_right hKLower hTheta
  have hLogTwo : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hLogIneq : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hLamBound : ∀ f, c.lam f ≤ k ^ 2 := fun f => (c.lead f).1.2.2.2
  have hSqLeCube2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hkLeCube : k ≤ k ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 3 by norm_num)
    simpa using this
  have hELocal : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by have := hLamBound f; omega
  have hz : ∀ m : Fin 2, logHouse (c.z (x m)) ≤ c.θ := fun m => by
    have := (hwl (x m)).2.2.2
    rw [hw m] at this
    simpa using this
  obtain ⟨j, M, hj, hMBound, hDeltaM, hM3, hjNe, hst⟩ := hCardIter F (c.z (x 0)) (c.z (x 1)) H.Δ c.θ hDiscNeZero (hz 0) (hz 1)
    hThetaLower5 (by linarith) hinf hnorm
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, a = c.z (x 0) + (j : 𝓞 F) * c.z (x 1) := ⟨_, rfl⟩
  rw [← ha] at hjNe hst
  have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 := hjNe (InfinitePlace.mk σ)
    have h2 : (InfinitePlace.mk σ) (((0 : 𝓞 F)) : F) = 0 := by simp
    rw [h0, h2, mul_zero] at h1
    linarith [Real.exp_pos (c.θ - 9)]
  have hLogCard2 : ∀ v : InfinitePlace F, c.θ - 9 - Real.log (finrank ℚ F) ≤ Real.log (v (a : F)) := by
    intro v
    have hpos : 0 < v (a : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast ha0)
    have h1 := Real.log_le_log (Real.exp_pos _) (hjNe v)
    rw [Real.log_exp, Real.log_mul hdNonneg.ne' hpos.ne'] at h1
    linarith
  have hLogNormBound : c.θ - 9 - Real.log (finrank ℚ F) ≤ logNorm2 a := by
    have hs := ArchimedeanReduction.finrank_mul_logNorm_eq_sum a ha0
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c.θ - 9 - Real.log (finrank ℚ F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hLogCard2 w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hm, ← hs] at hle
    exact le_of_mul_le_mul_left hle hdNonneg
  have hHouseBound : house ((a : 𝓞 F) : F) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ := by
    rw [ha]
    refine (house_add_natCast_mul_le _ _ j).trans ?_
    have h0 := (house_le_exp_log_house (c.z (x 0))).trans (Real.exp_le_exp.mpr (hz 0))
    have h1 := (house_le_exp_log_house (c.z (x 1))).trans (Real.exp_le_exp.mpr (hz 1))
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj' (Real.exp_pos c.θ).le]
  have haHeightLe : logHouse a ≤ c.θ + (Real.log 5 + Real.log (finrank ℚ F)) := by
    have hB : (1 : ℝ) ≤ (1 + 4 * finrank ℚ F) * Real.exp c.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hTheta)
    refine (logHouse_le_log_of_house_le hB hHouseBound).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log (1 + 4 * finrank ℚ F) ≤ Real.log 5 + Real.log (finrank ℚ F) := by
      rw [← Real.log_mul (by norm_num) hdNonneg.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    linarith
  have hu0 : ((2 : ℤ) : 𝓞 F) * H.Δ ≠ 0 := mul_ne_zero (by exact_mod_cast (two_ne_zero : (2 : ℤ) ≠ 0)) hDiscNeZero
  obtain ⟨m, hBetaLe, hBetaLower⟩ := hInvariant F Φ H.y (((2 : ℤ) : 𝓞 F) * H.Δ) 1 (12 * k ^ 3 * c.θ) hu0 H.mean
  obtain ⟨β, hβ⟩ : ∃ β : 𝓞 F, β = ((1 : ℤ) : 𝓞 F) + m * (((2 : ℤ) : 𝓞 F) * H.Δ) := ⟨_, rfl⟩
  rw [← hβ] at hBetaLe hBetaLower
  have hBetaNeZero : β ≠ 0 := by
    intro h0
    apply two_not_isUnit (F := F)
    refine isUnit_iff_exists_inv.mpr ⟨-(m * H.Δ), ?_⟩
    rw [hβ] at h0
    push_cast at h0 ⊢
    linear_combination -h0
  have hLogHouseTwo : logHouse (((2 : ℤ) : 𝓞 F)) ≤ Real.log 2 := logHouse_le_log_of_house_le (by norm_num) (by
    have e2 : ((((2 : ℤ) : 𝓞 F)) : F) = ((2 : ℤ) : F) := by norm_cast
    rw [e2, house_intCast]
    norm_num)
  have hcard : (Fintype.card Φ : ℝ) * (12 * k ^ 3 * c.θ) ≤ 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have := mul_le_mul_of_nonneg_right (show (Fintype.card Φ : ℝ) ≤ k by exact_mod_cast hΦ)
      (by positivity : (0 : ℝ) ≤ 12 * k ^ 3 * c.θ)
    calc _ ≤ (k : ℝ) * (12 * k ^ 3 * c.θ) := this
      _ = 12 * ((k : ℝ) ^ 4 * c.θ) := by ring
  have hPowLe : logHouse (((2 : ℤ) : 𝓞 F) * H.Δ) + Fintype.card Φ * (12 * k ^ 3 * c.θ) + Real.log (3 * idealApproximationConstant F) ≤
      Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := by
    have b1 := log_house_mul_le4 (((2 : ℤ) : 𝓞 F)) H.Δ
    have b2 : logHouse H.Δ + Real.log (3 * idealApproximationConstant F) ≤ c.θ / 32 := by linarith
    have first_index_card_le_two_pow_T : logHouse (((2 : ℤ) : 𝓞 F) * H.Δ) ≤ Real.log 2 + logHouse H.Δ := by linarith
    refine le_trans (add_le_add (add_le_add first_index_card_le_two_pow_T hcard) le_rfl) ?_
    linarith
  have hBetaBound10 : logHouse β ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) := hBetaLe.trans hPowLe
  have hBetaMulBound2 : ∀ f, logHouse (β * H.y f) ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) :=
    fun f => (hBetaLower f).trans hPowLe
  have hBetaSpec9 : HasConstantTaylorJet n β := by
    have hF := hFlat10 (𝓞 F) n
    have e1 : β = ((1 : ℤ) : 𝓞 F) + H.Δ * (m * ((2 : ℤ) : 𝓞 F)) := by rw [hβ]; ring
    rw [e1]
    exact (hF.2.1 _ _ (hF.1 1) (hDeltaMap _)).1
  have haSpec11 : HasConstantTaylorJet n a := by
    have hF := hFlat10 (𝓞 F) n
    have hZero := (hwl (x 0)).2.2.1
    have hLt := (hwl (x 1)).2.2.1
    have hj1 : HasConstantTaylorJet n ((j : ℤ) : 𝓞 F) := hF.1 j
    rw [Int.cast_natCast] at hj1
    rw [ha]
    exact (hF.2.1 _ _ hZero (hF.2.1 _ _ hj1 hLt).2.2).1
  refine ⟨j, a, M, β, hj, ha0, hMBound, hBetaNeZero, by linarith, by linarith, by linarith [HeightElimination.logHouse_nonneg2 M], by linarith, ?_⟩
  intro q i hq hi1 hDivUpper hiBound3
  obtain ⟨Y', e', hZIm, hU, hSmallProd, hSmallBound3, hFinitePlus, hFiberAux6, hSumZero3⟩ := hFiber F ι κ Φ Ψ n k c H q i hk hΦ hq hi1 hDivUpper hiBound3
  have hYLeft3 : ∀ l, Y' (.inl l) = c.z l := fun l => (hZIm l).1
  have heLeft : ∀ l, e' (.inl l) = c.w l * i := fun l => (hZIm l).2
  set L : ℝ := Real.log q with hLDef
  have hqLower : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqLower
  have hLogTwoGt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL : 0 < L := by linarith
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hiBound3
  have hiBound : L ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hi hL.le; linarith
  have hTheta7 : c.θ ≤ i * L + L := by linarith
  have hMulLLe : 81 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right hKLower hL.le
  have hCubeMulLLe : (k : ℝ) ^ 3 * L ≤ (k : ℝ) ^ 4 * L := mul_le_mul_of_nonneg_right hCubeLeFourth3 hL.le
  have hThetaMulUpper3 : (k : ℝ) ^ 4 * c.θ ≤ (k : ℝ) ^ 4 * (i * L) + (k : ℝ) ^ 4 * L := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hTheta7 (by positivity)
  have hiLMulLeTheta : (k : ℝ) ^ 4 * (i * L) ≤ (k : ℝ) ^ 4 * c.θ := mul_le_mul_of_nonneg_left hi1 (by positivity)
  have hiLLeMul : (i : ℝ) * L ≤ (k : ℝ) ^ 4 * (i * L) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) ^ 4 by linarith) (by positivity : (0 : ℝ) ≤ i * L)
    linarith
  have hPowThetaNonneg : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = i / 2 := ⟨_, rfl⟩
  have hLower : 2 * h ≤ i := by rw [hh]; exact Nat.mul_div_le i 2
  have hhAux : i ≤ 2 * h + 1 := by omega
  have hNe : h ≤ 7 * i := by omega
  have hTwoHLeI : 2 * (h : ℝ) ≤ i := by exact_mod_cast hLower
  have hiLeTwoHAddOne : (i : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hhAux
  have hTwoHLLeIL : 2 * ((h : ℝ) * L) ≤ i * L := by
    have := mul_le_mul_of_nonneg_right hTwoHLeI hL.le; linarith
  have hiLUpper : (i : ℝ) * L ≤ 2 * ((h : ℝ) * L) + L := by
    have := mul_le_mul_of_nonneg_right hiLeTwoHAddOne hL.le; linarith
  have hhLNonneg : 0 ≤ (h : ℝ) * L := by positivity
  have hcs : ((7 * i - h : ℕ) : ℝ) = 7 * (i : ℝ) - h := by rw [Nat.cast_sub hNe]; push_cast; ring
  have hLogNormBound : Real.log (((q ^ (7 * i - h) : ℕ)) : ℝ) = (7 * (i : ℝ) - h) * L := by
    rw [Nat.cast_pow, Real.log_pow, hcs]
  have hNPos : (0 : ℝ) < (((q ^ (7 * i - h) : ℕ)) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (by linarith) _
  have hNCubeLe : Real.exp (3 * c.θ) ≤ (((q ^ (7 * i - h) : ℕ)) : ℝ) :=
    (Real.exp_le_exp.mpr (by rw [hLogNormBound]; linarith)).trans_eq (Real.exp_log hNPos)
  obtain ⟨s, t, hstSpec, hDiscNe, hNM, hls, hlt⟩ := hst _ hNCubeLe
  rw [hLogNormBound] at hls hlt
  obtain ⟨Y, hY⟩ : ∃ Y : BinaryExtendedVar ι Φ Ψ → 𝓞 F, Y = Sum.elim Y' (Sum.elim ![a, s, t, M, β] fun f => β * H.y f) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : BinaryExtendedVar ι Φ Ψ → ℕ, e = Sum.elim e' (Sum.elim ![i, 6 * i, 6 * i, h, 13 * k ^ 4 * i]
      fun f => (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) := ⟨_, rfl⟩
  have localVectors : ∀ l, Y (.inl l) = Y' l := fun l => by rw [hY]; rfl
  have va : Y (.inr (.inl 0)) = a := by rw [hY]; rfl
  have endpointPermutation : Y (.inr (.inl 1)) = s := by rw [hY]; rfl
  have shiftedTeich : Y (.inr (.inl 2)) = t := by rw [hY]; rfl
  have hYM : Y (.inr (.inl 3)) = M := by rw [hY]; rfl
  have hBetaVal3 : Y (.inr (.inl 4)) = β := by rw [hY]; rfl
  have hvLe : ∀ f, Y (.inr (.inr f)) = β * H.y f := fun f => by rw [hY]; rfl
  have hPt : ∀ l, e (.inl l) = e' l := fun l => by rw [he]; rfl
  have hFactorEq2 : e (.inr (.inl 0)) = i := by rw [he]; rfl
  have hNegS : e (.inr (.inl 1)) = 6 * i := by rw [he]; rfl
  have intervalProjection2 : e (.inr (.inl 2)) = 6 * i := by rw [he]; rfl
  have hBezout3 : e (.inr (.inl 3)) = h := by rw [he]; rfl
  have eβ : e (.inr (.inl 4)) = 13 * k ^ 4 * i := by rw [he]; rfl
  have hScale8 : ∀ f, e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i := fun f => by rw [he]; rfl
  have hAlgSize5 : ∀ (X : 𝓞 F) (E' : ℕ), 13 * k ^ 4 * i ≤ E' → E' ≤ 23 * k ^ 4 * i →
      logHouse X ≤ Real.log 2 + c.θ / 32 + 12 * ((k : ℝ) ^ 4 * c.θ) →
      (E' : ℝ) * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        logHouse X - E' * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F)) := by
    intro X E' h1 h2 hX
    have c1 : (13 : ℝ) * k ^ 4 * i ≤ E' := by exact_mod_cast h1
    have c2 : (E' : ℝ) ≤ 23 * k ^ 4 * i := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right c1 hL.le
    have rho_inv_mul_rho := mul_le_mul_of_nonneg_right c2 hL.le
    rw [← hLDef]
    constructor <;> linarith
  have hef : ∀ f, 13 * k ^ 4 * i ≤ (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ∧
      (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i ≤ 23 * k ^ 4 * i := fun f => by
    have h1 := hELocal f
    have h3 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    constructor
    · exact Nat.mul_le_mul_right i (by omega)
    · exact Nat.mul_le_mul_right i (by omega)
  have hExp : ∀ f ψ, (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + c.mu f ψ * i =
      13 * k ^ 4 * i + (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * i := fun f ψ => by
    rw [← add_mul, ← add_mul]
    congr 1
    have := hELocal f
    omega
  refine ⟨Y, e, fun l => ⟨by rw [localVectors]; exact hYLeft3 l, by rw [hPt]; exact heLeft l⟩, by rw [localVectors]; exact hU,
    ⟨by rw [localVectors]; exact hSmallProd, by rw [hPt]; exact hSmallBound3⟩, fun f ψ => by rw [hPt]; exact (hFinitePlus f ψ).1, ⟨va, hFactorEq2⟩,
    ⟨hYM, by rw [hBezout3, hh]⟩, fun f => ⟨hvLe f, hScale8 f⟩, ?_, ?_⟩
  ·
    intro l
    rcases l with l | r | f
    · rw [localVectors, hPt]
      obtain ⟨h1, h2, h3⟩ := hFiberAux6 l
      exact ⟨h1, h2, by linarith⟩
    · obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
        fin_cases r <;> simp
      ·
        rw [va, hFactorEq2]
        refine ⟨haSpec11, by linarith, by linarith⟩
      ·
        rw [endpointPermutation, hNegS]
        obtain ⟨s', hs'⟩ := hstSpec
        refine ⟨by rw [hs']; exact hDeltaMap s', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [shiftedTeich, intervalProjection2]
        obtain ⟨t', ht'⟩ := hDiscNe
        refine ⟨by rw [ht']; exact hDeltaMap t', by push_cast; linarith, by push_cast; linarith⟩
      ·
        rw [hYM, hBezout3]
        obtain ⟨M', hM'⟩ := hDeltaM
        refine ⟨by rw [hM']; exact hDeltaMap M', by linarith, by linarith⟩
      ·
        rw [hBetaVal3, eβ]
        exact ⟨hBetaSpec9, hAlgSize5 β _ le_rfl (Nat.mul_le_mul_right i (by omega)) hBetaBound10⟩
    ·
      rw [hvLe, hScale8]
      obtain ⟨y'', hTransformed⟩ := hy' f
      refine ⟨by rw [hTransformed, show β * (H.Δ * y'') = H.Δ * (β * y'') by ring]; exact hDeltaMap _,
        hAlgSize5 _ _ (hef f).1 (hef f).2 (hBetaMulBound2 f)⟩
  ·
    have hqPos2 : (q : F) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hBoxOrth : (fun l => (Y l : F) / (q : F) ^ e l) ∘ Sum.inl = fun l => (Y' l : F) / (q : F) ^ e' l := by
      funext l; simp only [Function.comp_apply, localVectors, hPt]
    have hScaledLeft : (fun l => (Y l : F) / (q : F) ^ e l) ∘ (Sum.inl ∘ Sum.inl) =
        fun l => (c.z l : F) / (q : F) ^ (c.w l * i) := by
      funext l; simp only [Function.comp_apply, localVectors, hPt, hYLeft3, heLeft]
    intro r
    rcases r with r | (_ | _) | ⟨f, ψ⟩
    · simp only [binaryExtendedSystem]
      rw [aeval_rename, hBoxOrth]
      exact hSumZero3 r
    ·
      simp only [binaryExtendedSystem, map_sub, map_mul, map_natCast, aeval_X]
      simp only [va, hFactorEq2, localVectors, hPt, hYLeft3, heLeft, hw 0, hw 1, one_mul]
      rw [ha]
      push_cast
      ring
    ·
      simp only [binaryExtendedSystem, map_sub, map_mul, aeval_X]
      simp only [hYM, hBezout3, endpointPermutation, hNegS, va, hFactorEq2, shiftedTeich, intervalProjection2, localVectors, hPt, hYLeft3, heLeft, hw 1, one_mul]
      rw [div_pow_mul_div_pow _ _ (show 6 * i + i = 7 * i by ring),
        div_pow_mul_div_pow _ _ (show 6 * i + i = 7 * i by ring)]
      have hPowBound8 : (q : F) ^ (7 * i) = (q : F) ^ (7 * i - h) * (q : F) ^ h := by
        rw [← pow_add, Nat.sub_add_cancel hNe]
      have hMq : (M : F) / (q : F) ^ h = ((((q ^ (7 * i - h) : ℕ) : 𝓞 F) * M : 𝓞 F) : F) / (q : F) ^ (7 * i) := by
        rw [hPowBound8]
        push_cast
        rw [mul_div_mul_left _ _ (pow_ne_zero _ hqPos2)]
      rw [hMq, ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      rw [hNM]
      push_cast
      ring
    ·
      simp only [binaryExtendedSystem]
      split_ifs with hψ
      · have hμ := (c.term f ψ hψ).1
        have hmAux : c.mu f ψ ≤ k ^ 2 := hμ.2.2.2
        simp only [map_sub, map_mul, aeval_X, aeval_rename, hScaledLeft, aeval_div_pow_of_weighted_homogeneous c.w c.z (q : F) i _ hμ.2.2.1]
        simp only [hBetaVal3, eβ, localVectors, hPt, (hFinitePlus f ψ).2 hψ, (hFinitePlus f ψ).1, hvLe, hScale8, min_eq_left hmAux]
        rw [div_pow_mul_div_pow _ _ rfl, div_pow_mul_div_pow _ _ (hExp f ψ)]
        push_cast
        ring
      · simp

end ArithmeticCore.Flat
