/- Reading edition
Proves that the product of the different ideal and its radical is nonzero and bounds its
logarithmic absolute norm using the field constant.
-/

import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.NumberFields.B.BalancedIntegralRepresentativesPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2
import P.NumberFields.B.BalancedAlgebraicIntegerFactorizationPart2
import P.Arithmetic.P.ProjectiveHeightFromNormFormula
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace BasePairExistence

variable {F : Type} [Field F] [NumberField F]

theorem different_power_ne_bot : differentTimesRadical F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem log_norm_different_radical_mul_le :
    Real.log (Ideal.absNorm (differentTimesRadical F)) ≤ 2 * (finrank ℚ F * logRootDiscriminant F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hSumBound7 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have hDPos : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [hSumBound7]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd hDPos (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have hPos2 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have hlog : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * logRootDiscriminant F := by
    rw [logRootDiscriminant, hSumBound7, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold differentTimesRadical
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hDPos.ne') (by exact_mod_cast hPos2.ne'), hlog]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * logRootDiscriminant F := by
    rw [← hlog]
    exact Real.log_le_log (by exact_mod_cast hPos2) (by exact_mod_cast hR)
  linarith

end BasePairExistence


open BasePairExistence ArithmeticCore.NumberFields.CoordDual.Data2.BalancedIntegralPairExists ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension.MainProof3 in
theorem height_bound_of_squarefree_form : BasePairReduction := by
  intro hB F _ _ x hx0 hx1
  have hP : ArithmeticCore.Gadget.ProjectiveHeightFormula := ArithmeticCore.Gadget.projective_height_of_quotient_formula ArithmeticCore.F.height_norm_formula
  obtain ⟨hFieldConstantLe, hMuUpper, -⟩ := ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F
  obtain ⟨p, q, hqPos2, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hqPos2
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hTransfer7 : (q : F) ≠ 0 := by exact_mod_cast hq
  have hpAux5 : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have hSubNe2 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self hpAux5]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < idealApproximationConstant F := by linarith
  have hHeight : 0 ≤ StatementData.ht ((p : F) / q) := by unfold StatementData.ht; positivity
  have hFrameEstimate : 0 ≤ taylorJetHeightBound 2 F := by unfold taylorJetHeightBound; positivity
  have hMPos : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 hTransfer7)
  have hNondeg := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, hNSpec⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2 -
      Real.log (idealApproximationConstant F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, idealApproximationConstant F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) := by
    intro w
    rw [hNSpec]; dsimp only
    rw [Real.exp_sub (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2 - Real.log (idealApproximationConstant F)),
      Real.exp_sub (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2), Real.exp_log hμ, Real.exp_log (hMPos w)]
    have := (hMPos w).ne'
    field_simp
  have hProdBound : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (taylorJetHeightBound 2 F - 2 - Real.log (idealApproximationConstant F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [hNSpec]
    calc ∏ w : InfinitePlace F, Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2 -
          Real.log (idealApproximationConstant F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2 -
          Real.log (idealApproximationConstant F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2 -
          Real.log (idealApproximationConstant F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (taylorJetHeightBound 2 F - 2 - Real.log (idealApproximationConstant F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (absNorm_span_pair_pos hq), div_eq_mul_inv]
  have hSNe : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coe_span_pair_ne_zero hq
  have hJNe : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (differentTimesRadical F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hSNe) (FractionalIdeal.coeIdeal_ne_zero.2 different_power_ne_bot)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (differentTimesRadical F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [hProdBound, map_mul, Rat.cast_mul, abs_norm_inv_span_pair, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (differentTimesRadical F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact different_power_ne_bot)
    have hLogEq6 : Real.log (idealApproximationConstant F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + logRootDiscriminant F := by
      unfold idealApproximationConstant
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hLogD : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * logRootDiscriminant F ≤ taylorJetHeightBound 2 F - 2 - Real.log (idealApproximationConstant F) := by
      rw [hLogEq6]; unfold taylorJetHeightBound; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (differentTimesRadical F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (taylorJetHeightBound 2 F - 2 - Real.log (idealApproximationConstant F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans log_norm_different_radical_mul_le ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N hJNe (fun w => by rw [hNSpec]; exact Real.exp_pos _) hnorm
  have hJSpec12 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (differentTimesRadical F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (differentTimesRadical F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ hSNe, one_mul]
  have hMemS : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (differentTimesRadical F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← hJSpec12]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, hLimitEq, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hMemS p (Ideal.subset_span (by simp)))
  obtain ⟨c, hcLarge, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hMemS q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hNPos : ∀ w, 0 < N w := fun w => by rw [hNSpec]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [hNPos w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hMPos w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (hMPos w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have hMaxEq3 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have hABound4 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxEq3]; exact le_max_left _ _) (hU w).2
  have hCBound9 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxEq3]; exact le_max_right _ _) (hU w).2
  have hCastSub2 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [hCastSub2, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [hCastSub2]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have hTheta : 0 ≤ StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F := by linarith
  have he : Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F) =
      Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have hENonneg := Real.exp_pos (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2)
  have h6 : 6 * Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) ≤
      Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F) := by
    have hPow27 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have hSixBound4 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [hPow27]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left hSixBound4 hENonneg.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2)) →
      logHouse z ≤ StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F := by
    intro z hz
    have := log_house_le_log_of_house_le (Real.one_le_exp hTheta) (house_le_of_forall_place_le4 fun w => (hz w).trans h6)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨hLimitEq, Ideal.sub_mem _ hcLarge hLimitEq⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have hNonzero : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hpAux5) (mul_ne_zero hu0 hSubNe2)) (mul_ne_zero hu0 hTransfer7)
    apply hNonzero
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [hABound4 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, hABound4 w, hCBound9 w]
  · rw [hac]; exact hlh c fun w => by linarith [hCBound9 w]
  · linarith
  · have hE : Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 3) * 2 ≤
        Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) := by
      have : Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 2) =
          Real.exp (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (StatementData.ht ((p : F) / q) + taylorJetHeightBound 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← hMaxEq3] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end ArithmeticCore.Flat.ExplicitAbc
