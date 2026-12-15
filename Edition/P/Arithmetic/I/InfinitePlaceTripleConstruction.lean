/- Reading edition
Uses fractional ideal approximation to construct divisible triples satisfying a linear
form relation and simultaneous logarithmic bounds at every infinite place.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace ArithmeticCore.Flat.One
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace InfinitePlaceTripleExistence

variable {F : Type} [Field F] [NumberField F]

private theorem infinite_place_le_house7 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem house_le_of_places_le2 {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem place_le_exp_of_log_house_le {x : 𝓞 F} {c : ℝ} (h : logHouse x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold logHouse at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (infinite_place_le_house7 v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem infinite_place_pos_of_ne_zero2 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem log_house_le_of_log_places_le2 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : logHouse x ≤ c := by
  unfold logHouse
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (house_le_of_places_le2 fun v => (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero2 hx v)).1 (h v))

private theorem log_bounds_of_exp_third_bounds {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem log_place_mul (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (infinite_place_pos_of_ne_zero2 hx v).ne' (infinite_place_pos_of_ne_zero2 hy v).ne']

omit [NumberField F] in
private theorem log_place_pow (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem sum_mult_mul_log_infinite_place_nonneg {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (infinite_place_pos_of_ne_zero2 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

private theorem exists_multiple_in_place_intervals (hB : fractionalIdealPlaceBounds) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * idealApproximationConstant F) + logNorm2 c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < idealApproximationConstant F := by linarith [(ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1]
  have h3μ : (0 : ℝ) < 3 * idealApproximationConstant F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * idealApproximationConstant F) with hConstDef7
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hSumMult5 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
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
      simp only [hConstDef7, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSumMult5]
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

private theorem log_three_le_four_thirds : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end InfinitePlaceTripleExistence

open InfinitePlaceTripleExistence in
theorem infinite_place_triple_reduction : InfinitePlaceTripleReduction := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, hLowerBound⟩, ⟨-, -, hΔ, hDelta13⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : joinedRays j a b ≠ 0 := hLowerBound j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ idealApproximationConstant F := (ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F).2.1
  have hLogNonneg29 : 0 ≤ Real.log (3 * idealApproximationConstant F) := Real.log_nonneg (by linarith)
  have hLogHouseNonneg : 0 ≤ logHouse Δ := Real.log_nonneg (le_max_left _ _)
  have hTheta : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((joinedRays j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (infinite_place_pos_of_ne_zero2 hl v)).2 (place_le_exp_of_log_house_le (hll j) v)
  have hListSum := sum_mult_mul_log_infinite_place_nonneg hl
  have hSumMult5 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDeltaAux5 := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Δ Δ hΔ hΔ
  have hLogBound9 : Real.log 3 ≤ 4 / 3 := log_three_le_four_thirds
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((joinedRays j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((joinedRays j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have hsTheta : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, hDeltaDvdY, hYNonneg, hTotalBound⟩ := exists_multiple_in_place_intervals hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((joinedRays j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hSumMult5,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * idealApproximationConstant F) + logNorm2 Δ ≤ θ / 32 := by linarith [hDeltaAux5.2.1]
    have h1 : (Real.log (3 * idealApproximationConstant F) + logNorm2 Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg hTheta (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have hLogBounds : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => log_bounds_of_exp_third_bounds (infinite_place_pos_of_ne_zero2 hYNonneg v) (hTotalBound v)
  have hHouseLe4 : logHouse Y ≤ θ := log_house_le_of_log_places_le2 hYNonneg hTheta fun v => (hLogBounds v).2.trans (hsTheta v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ hYNonneg)
  have hNY := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Δ (Y ^ r) hΔ (pow_ne_zero _ hYNonneg)
  have hNGrowthBound := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F Y Y hYNonneg hYNonneg
  obtain ⟨n, hComparison5, hnNonneg, hnb⟩ := exists_multiple_in_place_intervals hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, hSumMult5]
      rw [hNY.2.2.1, hNGrowthBound.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * logNorm2 Y ≤ r * θ := mul_le_mul_of_nonneg_left (hNGrowthBound.2.1.trans hHouseLe4) (by linarith)
      have hBounds2 : Real.log (3 * idealApproximationConstant F) + (logNorm2 Δ + r * logNorm2 Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [hDeltaAux5.2.1]
      exact mul_le_mul_of_nonneg_left hBounds2 hd.le)
  have hnLog : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => log_bounds_of_exp_third_bounds (infinite_place_pos_of_ne_zero2 hnNonneg v) (hnb v)
  obtain ⟨ε, rfl⟩ := hComparison5
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul hnNonneg
  set E : 𝓞 F := Δ * ε * joinedRays j a b with hE
  have hENonneg : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * joinedRays j a b = Y ^ r * E := by rw [hE]; ring
  have hLogE : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [log_place_mul v hnNonneg hl, log_place_mul v (pow_ne_zero _ hYNonneg) hENonneg, log_place_pow] at h
    have h4 := mul_le_mul_of_nonneg_left (hLogBounds v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (hnLog v).2
    linarith
  have hw : RelationIndex3.lossWeight ((j, none) : RelationIndex3 r) = ![1, 2, r + 1] := rfl
  have he : RelationIndex3.e ((j, none) : RelationIndex3 r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨hYNonneg, hDeltaDvdY, by simpa using hHouseLe4⟩
    · exact ⟨hENonneg, (show Δ ∣ E from ⟨ε * joinedRays j a b, by rw [hE]; ring⟩), by simpa using log_house_le_of_log_places_le2 hENonneg (by linarith) hLogE⟩
    · refine ⟨hnNonneg, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := log_house_le_of_log_places_le2 hnNonneg (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (hnLog v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * joinedRays j a b = Y ^ (RelationIndex3.e ((j, none) : RelationIndex3 r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (hLogBounds v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (hnLog v).1
    nlinarith [mul_le_mul_of_nonneg_left hLogBound9 (by linarith : (0 : ℝ) ≤ r + 1)]

end ArithmeticCore.Flat.One
