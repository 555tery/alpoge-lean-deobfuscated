/- Reading edition
Uses fractional ideal place bounds to represent a sufficiently large height element by a
divisible integral pair with controlled house and ideal norm.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.NumberFields.B.BalancedIntegralRepresentativesPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.Arithmetic.P.ProjectiveHeightFromNormFormula
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.Flat.One
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace BasePairExistence

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_le_house6 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_of_forall_infinite_place_le5 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem log_house_le_of_infinite_place_le_exp2 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : logHouse x ≤ c := by
  unfold logHouse
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (house_le_of_forall_infinite_place_le5 h)

omit [NumberField F] in
private theorem infinite_place_pos_of_ne_zero {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem infinite_place_nonneg (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem infinite_place_sub_le2 (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem place_two_mul (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem twelve_le_exp_five : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

private theorem exists_nonzero_multiple_in_place_bounds (hB : fractionalIdealPlaceBounds) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * idealApproximationConstant F) + logNorm2 c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < idealApproximationConstant F := by linarith [(ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1]
  have h3μ : (0 : ℝ) < 3 * idealApproximationConstant F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * idealApproximationConstant F) with hConstDef7
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * logNorm2 c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← ArithmeticCore.NumberFields.CoordDual.Data2.LogNormProperties.log_abs_norm_eq_degree_mul_log_norm c hc, Real.exp_log hpos]
  have hProdBound : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * idealApproximationConstant F) := by
      simp only [hConstDef7, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMult]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact hProdBound)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hWitness := hw v
    have e1 : idealApproximationConstant F * N v = T v / 3 := by simp only [hConstDef7]; field_simp
    have e2 : 3 * idealApproximationConstant F * N v = T v := by simp only [hConstDef7]; field_simp
    exact ⟨e1 ▸ hWitness.1, e2 ▸ hWitness.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end BasePairExistence

open BasePairExistence in
theorem base_pair_reduction : BasePairReduction := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν hNuBound6
  have hP : ArithmeticCore.Gadget.ProjectiveHeightFormula := ArithmeticCore.Gadget.projective_height_of_quotient_formula ArithmeticCore.F.height_norm_formula
  have hC := ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds
  have hμ : 2 ≤ idealApproximationConstant F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * idealApproximationConstant F := by linarith
  have hMult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have hcBound3 : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, hqPos2, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hqPos2
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := ArithmeticCore.NumberFields.CoordDual.Data2.balanced_pair_of_place_bounds hB hP hC F p q hq
  have hCrossMul2 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -hCrossMul2
  have hDiffNe3 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := StatementData.ht ((p : F) / q) with hh
  have hhNonneg2 : 0 ≤ h := by rw [hh]; unfold StatementData.ht; positivity
  have hLogNonneg29 : 0 ≤ Real.log (3 * idealApproximationConstant F) := Real.log_nonneg (by linarith)
  have hLogHouseNonneg : 0 ≤ logHouse Δ := Real.log_nonneg (le_max_left _ _)
  have hSignBound : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have hTheta : 0 ≤ θ := by linarith
  obtain ⟨M, hMDef⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have hScaleEq11 : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [hMDef]
  have hMBound : ∀ w, 0 < M w := fun w => by rw [hScaleEq11]; exact lt_max_of_lt_right (infinite_place_pos_of_ne_zero hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [hScaleEq11]; exact le_max_left _ _
  have hqLe3 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [hScaleEq11]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * idealApproximationConstant F * Real.exp h := fun w => by rw [hScaleEq11]; exact (hM w).2
  have hSumBound11 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * idealApproximationConstant F) + h) := by
    rw [← hMult, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * idealApproximationConstant F) + h = Real.log (3 * idealApproximationConstant F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (hMBound w) (hM3 w)
  have hDeltaAux5 := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * idealApproximationConstant F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * idealApproximationConstant F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, hDeltaUnit2, hu0, hUpperBound7⟩ := exists_nonzero_multiple_in_place_bounds hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [hMBound w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [hMBound w]), Real.log_exp,
        Real.log_mul (by norm_num) (hMBound w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, hMult]
    have hBounds2 : (Real.log (3 * idealApproximationConstant F) + logNorm2 Δ) + (Real.log (3 * idealApproximationConstant F) + h) ≤
        θ - Real.log 4 := by linarith [hDeltaAux5.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hBounds2 hd.le])
  have hUpper : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (hUpperBound7 w).2 hz (infinite_place_nonneg w _) (by have := hMBound w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (hMBound w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [hqLe3 w, hMBound w]
  have hTwoPBound : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← hcBound3]; norm_cast
    rw [e, place_two_mul]; linarith [hP₁ w, hMBound w]
  have hTwoQBound : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← hcBound3]; norm_cast
    rw [e, place_two_mul]; linarith [hqLe3 w, hMBound w]
  have hTwoDiffBound : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← hcBound3]; norm_cast
    rw [e, place_two_mul]; linarith [hqLe3 w, hP₁ w, infinite_place_sub_le2 w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← hcBound3]; norm_cast
    rw [e]
    have := infinite_place_sub_le2 w (q₁ : F) (2 * p₁)
    rw [place_two_mul] at this
    linarith [hqLe3 w, hP₁ w, hMBound w]
  have hSAux : ∀ j : Fin 3, joinedRays j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [joinedRays, exists_root_of_pow_eq] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left hDeltaUnit2 _, dvd_mul_of_dvd_left hDeltaUnit2 _, hΔ, ?_⟩,
    ⟨log_house_le_of_infinite_place_le_exp2 hTheta fun w => hUpper w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← hcBound3]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [hSAux j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 hDiffNe3)]
  · linarith
  · intro j; rw [hSAux j]; fin_cases j
    exacts [log_house_le_of_infinite_place_le_exp2 hTheta fun w => hUpper w _ (hbq w), log_house_le_of_infinite_place_le_exp2 hTheta fun w => hUpper w _ (hTwoPBound w),
      log_house_le_of_infinite_place_le_exp2 hTheta fun w => hUpper w _ (hTwoDiffBound w)]
  · intro w
    have hFactorEq2 : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← hcBound3]; norm_cast
    have hIdentity5 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hFactorEq2, hIdentity5, map_mul, map_mul, ← mul_max_of_nonneg _ _ (infinite_place_nonneg w _)]
    have hMatrixAux : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [hScaleEq11]
      refine max_le ?_ (le_max_right _ _)
      have h1 := infinite_place_sub_le2 w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, place_two_mul] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have hMNe3 := (hMBound w).ne'
    have hLow4 : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (hUpperBound7 w).1 (hMBound w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) twelve_le_exp_five
      _ ≤ w (u : F) * M w := hLow4
      _ ≤ _ := mul_le_mul_of_nonneg_left hMatrixAux (infinite_place_nonneg w _)
  · have hXZero : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have hUpper6 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have hJPos : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast ArithmeticCore.NumberFields.CoordDual.Data2.BalancedIntegralPairExists.absNorm_span_pair_pos hXZero
    have hNLeMul : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd hJPos (Ideal.absNorm_dvd_absNorm_of_le hUpper6)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      ArithmeticCore.NumberFields.CoordDual.Data2.BalancedIntegralPairExists.absNorm_span_pair_pos (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) hXZero
    have hwAux7 : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← hcBound3]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← hcBound3]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast hXZero) hQ, e1, e2]; linear_combination (2 * (u : F)) * hCrossMul2
    rw [hwAux7, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (infinite_place_pos_of_ne_zero hXZero w))]
      exact max_le (hUpper w _ (hTwoPBound w)) (hUpper w _ (hTwoQBound w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← hMult, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have hFinrank3 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos hNLeMul
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end ArithmeticCore.Flat.One
