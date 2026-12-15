/- Reading edition
Combines valuation bounds for products, power sums and polynomial evaluations with
logarithmic height estimates to establish the finite place interpolation reduction.
-/

module
public import P.Arithmetic.L.LocalValuationsAndOrbitInterpolation
public import P.Arithmetic.R.RationalValuationThresholdEquivalence

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.FinitePlaceInterpolation
open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L] {w : pairConsistencyIndicator L} {q : ℕ}

def ValuationLowerBound (w : pairConsistencyIndicator L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem valuation_prime_zpow_antitone (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  zpow_antitone_of_le_one (valuation_prime_ne_zero_of_over hq) (valuation_lt_one_of_over hq).le h

theorem ValuationLowerBound.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : ValuationLowerBound w q M y) : ValuationLowerBound w q N y :=
  (valuation_prime_zpow_antitone hq h).trans hy

theorem ValuationLowerBound.ne_zero_of_ne_zero (hq : Over w q) {N : ℤ} {y : L} (hy : ValuationLowerBound w q N y) : y ≠ 0 := by
  rintro rfl
  rw [ValuationLowerBound, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (valuation_prime_ne_zero_of_over hq) hy

theorem ValuationLowerBound.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : ValuationLowerBound w q M x) (hy : ValuationLowerBound w q N y) :
    ValuationLowerBound w q (M + N) (x * y) := by
  rw [ValuationLowerBound, zpow_add₀ (valuation_prime_ne_zero_of_over hq), map_mul]
  exact mul_le_mul' hx hy

theorem valuation_mul_le_one_of_mul_eq (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : ValuationLowerBound w q K c)
    (hd : ValuationAtMostPow w q M d) (he : ValuationAtMostPow w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine valuation_mul_le_one_of_clear_denom w (hc.ne_zero_of_ne_zero hq) h ?_
  rw [← map_mul]
  exact (valuation_at_most_pow_iff.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem valuation_mul_le_one_of_exp_sum (hq : Over w q) {M N : ℤ} {e x : L} (he : ValuationAtMostPow w q N e) (hx : ValuationAtMostPow w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  valuation_at_most_pow_zero_iff.1 ((he.mul hq hx).mono hq h)

theorem valuation_le_one_of_mem {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : LocalFrame L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.withinBounds k₁ k₂)
    (controlled_approx_of_same_point : A → Prop) (targetPredicate : ∀ i, E i → Prop) (hApproxDist : ∀ i x, controlled_approx_of_same_point x → targetPredicate i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (hProd : ∀ i σ, ValuationAtMostPow w q 0 (T.exceptionRateNNReal i σ))
    (hScaleEstimate13 : ∀ i σ, (targetPredicate i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ targetPredicate i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (targetPredicate i σ → ValuationAtMostPow w q 0 (T.z i σ)) ∧ ValuationAtMostPow w q (-B) (T.z i σ))
    (hg : ∀ i σ, (targetPredicate i σ → ValuationLowerBound w q a (T.g' i σ)) ∧ ValuationLowerBound w q G (T.g' i σ))
    (hep : ∀ x, ValuationAtMostPow w q 0 (T.f670928 x) ∧ (¬ controlled_approx_of_same_point x → ValuationAtMostPow w q N (T.f670928 x)))
    (hy : ∀ j x, (controlled_approx_of_same_point x → ValuationAtMostPow w q 0 (T.y j x)) ∧ ValuationAtMostPow w q (-B) (T.y j x))
    (hbe : ∀ x, (controlled_approx_of_same_point x → ValuationAtMostPow w q m (T.be x)) ∧ ValuationAtMostPow w q (-B) (T.be x))
    (hvp : ValuationAtMostPow w q a T.vp) (hβ : ValuationLowerBound w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : ValuationLowerBound w q a (∑ x, T.f670928 x ^ k₂)) :
    ∀ t ∈ T.forms2, ValuationAtMostPow w q 0 t := by
  have one : ValuationAtMostPow w q 0 1 := valuation_at_most_pow_zero_iff.2 (map_one _).le
  have eventually_low_gap_top : ∀ i σ, ¬ targetPredicate i σ → ValuationAtMostPow w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    valuation_at_most_pow_iff.2 (by rw [(hScaleEstimate13 i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, targetPredicate i σ → ValuationLowerBound w q 0 (T.ep' i σ) := fun i σ h => by rw [ValuationLowerBound, (hScaleEstimate13 i σ).1 h, zpow_zero]
  have upper : ∀ i σ, ValuationLowerBound w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : targetPredicate i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [ValuationLowerBound, (hScaleEstimate13 i σ).2 h, zpow_natCast]
  refine fun t ht => valuation_at_most_pow_zero_iff.2 (T.valuation_le_one_of_mem w (fun i σ => valuation_at_most_pow_zero_iff.1 (hProd i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : targetPredicate i σ
    · exact ((hScaleEstimate13 i σ).1 h).le
    · exact valuation_at_most_pow_zero_iff.1 ((eventually_low_gap_top i σ h).mono hq (by positivity))
  · by_cases h : targetPredicate i σ
    · exact valuation_mul_le_one_of_exp_sum hq (valuation_at_most_pow_zero_iff.2 ((hScaleEstimate13 i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact valuation_mul_le_one_of_exp_sum hq (eventually_low_gap_top i σ h) (hz i σ).2 (by omega)
  · have hQLower2 : T.coeff12 x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact valuation_mul_le_one_of_exp_sum hq (hep x).1 one le_rfl
      · exact valuation_mul_le_one_of_exp_sum hq (hep x).1 hvp (by omega)
      · by_cases h : controlled_approx_of_same_point x
        · exact valuation_mul_le_one_of_mul_eq hq hQLower2 hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact valuation_mul_le_one_of_mul_eq hq hQLower2 hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : controlled_approx_of_same_point x
      · exact valuation_mul_le_one_of_exp_sum hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact valuation_mul_le_one_of_exp_sum hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact valuation_mul_le_one_of_exp_sum hq (hep x).1 (hProd _ _) le_rfl
      · by_cases h : controlled_approx_of_same_point x
        · exact valuation_mul_le_one_of_mul_eq hq (hT.1 i x).1 ((hg _ _).1 (hApproxDist             i x h)) hvp (hep x).1 (by omega)
        · exact valuation_mul_le_one_of_mul_eq hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : controlled_approx_of_same_point x
        · exact valuation_mul_le_one_of_mul_eq hq (hT.1 i x).2 ((unit _ _ (hApproxDist              i x h)).mul hq ((hg _ _).1 (hApproxDist i x h))) hvp
            (hep x).1 (by omega)
        · exact valuation_mul_le_one_of_mul_eq hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using valuation_mul_le_one_of_mul_eq hq hT.2.2 hsum hvp one (by omega)

theorem power_sum_valuation_lower_bound (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (controlled_approx_of_same_point : A → Prop) {a₀ : A} (h₀ : controlled_approx_of_same_point a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, ValuationAtMostPow w q 0 (e x) ∧ (controlled_approx_of_same_point x → ValuationAtMostPow w q N (e x - 1)) ∧ (¬ controlled_approx_of_same_point x → ValuationAtMostPow w q N (e x))) :
    ValuationLowerBound w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter controlled_approx_of_same_point).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have hcBound4 : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have hWitness : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have hVal2 : ValuationLowerBound w q (padicValNat q c) (c : L) := by
    rw [ValuationLowerBound, valuation_natCast_eq_pow_padicValNat hq hc0.ne', zpow_natCast]
  have hRest : ValuationAtMostPow w q N (∑ x, (e x ^ k - if controlled_approx_of_same_point x then 1 else 0)) := ValuationAtMostPow.sum2 _ _ fun x _ => by
    split_ifs with h
    · exact ValuationAtMostPow.pow_sub_one hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : ValuationAtMostPow w q 0 (e x ^ k) := valuation_at_most_pow_zero_iff.2 (by
        rw [map_pow]
        exact pow_le_one' (valuation_at_most_pow_zero_iff.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if controlled_approx_of_same_point x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [ValuationLowerBound, hsum, valuation_add_eq_of_exponent_gap hq (by omega) hVal2 hRest]
  exact hVal2.mono hq (by omega)

theorem transfer_eval_div_valuation_upper {ι : Type} (Φ : EquivariantFamilyData L ι) {i : ι} (h : Φ.ControlledApprox w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : ValuationAtMostPow w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : ValuationAtMostPow w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, aeval_rat_alg_equiv, ← alg_equiv_div_rat_cast]
  exact (ValuationAtMostPow.map hγ).2 h₀

theorem transfer_eval_sub_valuation_lower {ι : Type} (Φ : EquivariantFamilyData L ι) {i j : ι} (h : Φ.ControlledApprox w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → ValuationLowerBound w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    ValuationLowerBound w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.diagonal_equalizer_stable γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have hNonzero : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [ValuationLowerBound, ← hi, ← hl', aeval_rat_alg_equiv, aeval_rat_alg_equiv, ← map_sub, hγ]
  exact h₀ l hNonzero

theorem prod_erase_valuation_lower_bound (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → ValuationLowerBound w q K (f j)) :
    ValuationLowerBound w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine ValuationLowerBound.mono hq ?_ (zpow_card_le_valuation_prod w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem valuation_place_primary_part {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (prodRatZPow Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, valuation_ratCast_eq_pow_padicValRat hq (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n),
    padic_val_prime_power_product hs n hP]

theorem weighted_log_sum_le {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem log_height_coeff_le_prime_sum_bound {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ interpolationExponent2 δ (B q)) {b : ℚ[X]}
    (hb : HasHeightBound b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ uniformInterpolationBound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := weighted_log_sum_le (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (interpolation_exponent_add_le δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ uniformInterpolationBound δ k₁ := by
    rw [uniformInterpolationBound]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have hTLe : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ uniformInterpolationBound δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right hTLe h4
  linarith [log_height_coeff_le_twice hb k]

theorem log_height_place_primary_part_le {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (prodRatZPow Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := weighted_log_sum_le (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [log_height_prime_power_product_le (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem scaled_exponent_le_interp_bound (δ k₁ : ℕ) (isActive2 : Bool) : conditionalDegreeBound δ isActive2 * (k₁ + 1) + 1 ≤ uniformInterpolationBound δ k₁ := by
  have h1 : conditionalDegreeBound δ isActive2 ≤ (δ + 1) ^ 5 := by
    rw [conditionalDegreeBound, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [uniformInterpolationBound]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end ArithmeticCore.UniformSelection.Loc.FinitePlaceInterpolation

open Polynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Loc.FinitePlaceInterpolation in
theorem ArithmeticCore.UniformSelection.Loc.finite_place_interpolation_reduction : ArithmeticCore.UniformSelection.Loc.finitePlaceInterpolationReduction := by
  intro _ _ _ _ hDirLatticeFormula hPairs hBase33 hLift20 δ k₁ k₂ hk₂
  refine ⟨uniformInterpolationBound δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ isActive2 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ isActive2 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ conditionalDegreeBound δ isActive2 := by
    cases isActive2
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [conditionalDegreeBound, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ conditionalDegreeBound δ isActive2 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true isActive2 with hc | hc
    · exact Or.inl (by rw [conditionalDegreeBound, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ separationExponent δ (B q) := fun i q => by
    have := hE i
    rw [separationExponent]
    gcongr
  choose θ hThetaDiff hHeightBound5 _ hIntegral16 hθ using fun i => exists_global_separating_polynomial hPairs hDirLatticeFormula hLift20 (S.coordinateFiber i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed hEstimate45 he0 hOneLeE4 using fun i => exists_global_orbit_valuation_poly hBase33 hLift20 (S.coordinateFiber i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => power_sum_valuation_lower_bound (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.thetaFiber a₀).ControlledApprox (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := interpolationExponent2 δ (B q)) hA
    (by rw [interpolationExponent2]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, hNonzero, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ uniformInterpolationBound δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, ValuationAtMostPow (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.thetaFiber a₀).ControlledApprox (w q) a → ValuationAtMostPow (w q) q (interpolationExponent2 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.thetaFiber a₀).ControlledApprox (w q) a → ValuationAtMostPow (w q) q (interpolationExponent2 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := exists_global_orbit_indicator hBase33 hLift20 (S.thetaFiber a₀) Ps w B (fun q => interpolationExponent2 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), log_height_coeff_le_prime_sum_bound k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).ne_zero_of_ne_zero (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊normalizedValue2 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, ValuationAtMostPow (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : ValuationLowerBound (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [ValuationLowerBound, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuation_le_zpow_floor_order (h q hq).1 (h1.ne_zero_of_ne_zero (h q hq).1)
    refine ⟨valuation_at_most_pow_iff.2 h2, exponent_le_floor_order (h q hq).1 (h1.ne_zero_of_ne_zero (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (zpow_strict_antitone_of_lt_one (valuation_prime_ne_zero_of_over (h q hq).1) (valuation_lt_one_of_over (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (conditionalDegreeBound δ isActive2 : ℤ) * (k₁ + 1) + 1 ≤ uniformInterpolationBound δ k₁ := by exact_mod_cast scaled_exponent_le_interp_bound δ k₁ isActive2
  have ha0 : (0 : ℤ) ≤ conditionalDegreeBound δ isActive2 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ conditionalDegreeBound δ isActive2 * k₁ := by positivity
  have hPreliminary : ∀ q, (B q : ℤ) ≤ uniformInterpolationBound δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (prime_power_product_ne_zero (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, prodRatZPow Ps fun _ => conditionalDegreeBound δ isActive2, prodRatZPow Ps fun q => m q - conditionalDegreeBound δ isActive2 * (k₁ + 1),
    ⟨?_, log_height_place_primary_part_le hs fun q _ => ?_, log_height_place_primary_part_le hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, hIntegral16, he0, hNonzero⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(hThetaDiff i).trans_le (by exact_mod_cast hE i), log_height_coeff_le_prime_sum_bound k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (separationExponent δ (B q)) hδ
        rw [interpolationExponent2]
        omega)) (hHeightBound5 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), log_height_coeff_le_prime_sum_bound k₁ (hE i) (fun q => by
        rw [interpolationExponent2]
        omega) (hEstimate45 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [hPreliminary q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [hPreliminary q]
  · obtain ⟨hq', -, -, hb, hzAux, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have hThetaEq12 : ∀ i σ, T.exceptionRateNNReal i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have hEpPrimeEval : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have hSplit5 : ∀ i σ, T.z i σ = v (𝒞.extraSets i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have hEvalE : ∀ a, T.f670928 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have hBeEval : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have hScale8 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evalAlgHom2 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (conditionalDegreeBound δ isActive2 : ℤ) :=
      f₂ ▸ valuation_place_primary_part hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - conditionalDegreeBound δ isActive2 * (k₁ + 1)) :=
      f₃ ▸ valuation_place_primary_part hs _ hq' hq
    refine valuation_le_one_of_mem T hq' hT (a := conditionalDegreeBound δ isActive2) (B := B q) (G := δ * separationExponent δ (B q))
      (N := interpolationExponent2 δ (B q)) (m := m q) ((S.thetaFiber a₀).ControlledApprox (w q)) (fun i => (S.coordinateFiber i (S.s i a₀)).ControlledApprox (w q))
      (fun i a ha => by rw [f₁]; exact S.coordinate_map_preserves_orbit ha i) (by rw [interpolationExponent2]; omega) (hm q hq).2.2
      (fun i σ => hThetaEq12 i σ ▸ (hθ i q hq).1 σ) (fun i σ => hEpPrimeEval i σ ▸ hOneLeE4 i q hq σ)
      (fun i σ => hSplit5 i σ ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hz₀ i), hzAux i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => hEvalE a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => hScale8 j a ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => hBeEval a ▸ ⟨fun hn => transfer_eval_div_valuation_upper _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuation_at_most_pow_iff.2 evalAlgHom2.le) ?_ ?_
    · refine prod_erase_valuation_lower_bound hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [hThetaEq12, hThetaEq12]
      exact transfer_eval_sub_valuation_lower _ hn hj _ (hθ i q hq).2.2
    · refine prod_erase_valuation_lower_bound hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [hThetaEq12, hThetaEq12]
      exact (not_le.1 (mt valuation_at_most_pow_iff.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [ValuationLowerBound, map_mul, map_pow, evalAlgHom2, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuation_prime_ne_zero_of_over hq')]
      exact valuation_prime_zpow_antitone hq' (by push_cast; omega)
    · simp only [hEvalE]
      exact psum e q hq (he q hq)
  · rw [padic_val_prime_power_product hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (normalizedValue2 (w q) q (v 𝒞.be (S.Θ a₀)))]
