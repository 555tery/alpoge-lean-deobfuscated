/- Reading edition
Combines local valuation inequalities with finite support arguments to bound the
logarithmic radical of j/1728 using weighted orders of j and j − 1728.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module
open scoped Classical

namespace ScaledJRadicalBound

variable {F : Type} [Field F] [NumberField F]

lemma order_zero_iff_valuation_eq_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    projectiveVanishingOrder v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold projectiveVanishingOrder at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [projectiveVanishingOrder, h]

lemma order_nonneg_iff_valuation_le_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ projectiveVanishingOrder v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold projectiveVanishingOrder
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma order_mul17 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold projectiveVanishingOrder
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma order_div6 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x / y) = projectiveVanishingOrder v x - projectiveVanishingOrder v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold projectiveVanishingOrder
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma order_pow11 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    projectiveVanishingOrder v (x ^ n) = n * projectiveVanishingOrder v x := by
  unfold projectiveVanishingOrder
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma valuation_nat_cast_le_one (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma order_nat_cast_nonneg3 (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ projectiveVanishingOrder v (n : F) :=
  (order_nonneg_iff_valuation_le_one (by exact_mod_cast hn)).2 (valuation_nat_cast_le_one v n)

lemma valuation_1728_eq_one_of_six_mul {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have hSixP : projectiveVanishingOrder v ((6 * p : ℕ) : F) = 0 :=
    (order_zero_iff_valuation_eq_one (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have hSixAux3 : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have hFactor1728 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ projectiveVanishingOrder v (2 : F) := by simpa using order_nat_cast_nonneg3 (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ projectiveVanishingOrder v (3 : F) := by simpa using order_nat_cast_nonneg3 (F := F) v (n := 3) (by norm_num)
  have hpn := order_nat_cast_nonneg3 (F := F) v hp
  have hFirstBound4 : (2 : F) ≠ 0 := by norm_num
  have sampleDegrees : (3 : F) ≠ 0 := by norm_num
  have hNormLeR : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [hSixAux3, order_mul17 (mul_ne_zero hFirstBound4 sampleDegrees) hNormLeR, order_mul17 hFirstBound4 sampleDegrees] at hSixP
  refine (order_zero_iff_valuation_eq_one (by norm_num)).1 ?_
  rw [hFactor1728, order_mul17 (pow_ne_zero _ hFirstBound4) (pow_ne_zero _ sampleDegrees), order_pow11, order_pow11]
  omega

lemma one_le_weighted_order_sum {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (orderWeight k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold orderWeight
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma scaled_j_radical_indicator_le (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ projectiveVanishingOrder v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ projectiveVanishingOrder v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (projectiveVanishingOrder v j) : ℤ) : ℝ) / 3 + ((max 0 (projectiveVanishingOrder v (j - 1728)) : ℤ) : ℝ) / 2 +
          (localOrderWeight m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hDataZ : (0 : ℝ) ≤ ((max 0 (projectiveVanishingOrder v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (projectiveVanishingOrder v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (localOrderWeight m k j v : ℝ) := by positivity
  by_cases h6 : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left h6]; linarith
  by_cases hUpperEstimate : 1 < v.valuation F j
  · rw [ite_eq_left hUpperEstimate]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 hUpperEstimate
  have h1728 := hm h6
  have ha : 0 ≤ projectiveVanishingOrder v j := (order_nonneg_iff_valuation_le_one hj).2 hint
  have hb : 0 ≤ projectiveVanishingOrder v (j - 1728) := by
    refine (order_nonneg_iff_valuation_le_one hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h1728]
    exact max_le hint le_rfl
  have hAux5 : localOrderWeight m k j v = orderWeight k (projectiveVanishingOrder v j) (projectiveVanishingOrder v (j - 1728)) := by
    unfold localOrderWeight
    rw [ite_eq_left (⟨h6, ha⟩ : _ ∧ _)]
  rw [hAux5, max_eq_right ha, max_eq_right hb]
  by_cases hab : projectiveVanishingOrder v j = 0 ∧ projectiveVanishingOrder v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h1728, div_one]
      exact (order_zero_iff_valuation_eq_one hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h1728, div_one]
      exact (order_zero_iff_valuation_eq_one hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ projectiveVanishingOrder v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ projectiveVanishingOrder v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (orderWeight k (projectiveVanishingOrder v j) (projectiveVanishingOrder v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : projectiveVanishingOrder v j ≠ 0 ∨ projectiveVanishingOrder v (j - 1728) ≠ 0 := by tauto
    have := one_le_weighted_order_sum ha hb hab' (hk h6 ha)
    linarith


lemma scaled_j_local_radical_le (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ projectiveVanishingOrder v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ projectiveVanishingOrder v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (projectiveVanishingOrder v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (projectiveVanishingOrder v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (localOrderWeight m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (scaled_j_radical_indicator_le v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma infinite_height_one_spectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have hOver : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ hPairAux3 using hOver
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [hPairAux3 q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have hSpan : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← hPairAux3 q, ← hPairAux3 r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at hSpan
  exact Subtype.ext (by simpa using hSpan)

lemma log_abs_norm_pos4 (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma radical_zero_of_all_places_bad {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : logarithmicRadical2 x = 0 := by
  have := infinite_height_one_spectrum (F := F)
  unfold logarithmicRadical2
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (log_abs_norm_pos4 v).ne'

lemma valuation_eq_one_of_not_mem_support_union {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma finsum_eq_sum_of_zero_outside2 (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v hWitness => by
    by_contra h
    exact hWitness (hf v (by simpa using h))

omit [NumberField F] in
lemma finsum_pred_eq_sum_indicator (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [finsum_eq_sum_of_zero_outside2 s _ fun v hWitness => by rw [finsum_eq_if]; simp [hP v hWitness]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma scaled_j_units_of_units {v : HeightOneSpectrum (𝓞 F)} {j : F} (h1728 : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h1728, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h1728, div_one, h2]

end ScaledJRadicalBound

open ScaledJRadicalBound in
theorem scaled_j_radical_bound_of_inputs : ScaledJRadicalBound := by
  intro hProductAux5 F _ _ W p k hΔ hp hk hUpperEstimate hAux5
  have hp0 : p ≠ 0 := by omega
  have hpAux3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hLogP3 : log 3 ≤ log p := Real.log_le_log (by norm_num) hpAux3
  have hLogThree : 0 < log 3 := Real.log_pos (by norm_num)
  have hHeight : 0 ≤ ht (jInv2 W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv2 W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (jInv2 W) := by positivity
    linarith
  set j := jInv2 W with hjInvDef
  by_cases hj : j = 0
  · rw [radical_zero_of_all_places_bad fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [radical_zero_of_all_places_bad fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have hcFour : W.c₄ ≠ 0 := fun h => hj (by simp [hjInvDef, jInv2, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ projectiveVanishingOrder v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ projectiveVanishingOrder v j := by
    intro v h6 ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : projectiveVanishingOrder v j = 3 * projectiveVanishingOrder v W.c₄ - projectiveVanishingOrder v W.Δ := by
        rw [hjInvDef, jInv2, order_div6 (pow_ne_zero _ hcFour) hΔ, order_pow11]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v h6 ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v hWitness
    rw [hs, Set.Finite.mem_toFinset] at hWitness
    exact ⟨valuation_eq_one_of_not_mem_support_union hj fun h => hWitness (Or.inl h),
      valuation_eq_one_of_not_mem_support_union hj' fun h => hWitness (Or.inr (Or.inl h)),
      valuation_eq_one_of_not_mem_support_union hc0 fun h => hWitness (Or.inr (Or.inr h))⟩
  have hCastNonneg2 := finsum_pred_eq_sum_indicator s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hWitness => by
      obtain ⟨h1, h2, h3⟩ := hout v hWitness
      have := scaled_j_units_of_units (valuation_1728_eq_one_of_six_mul hp0 h3) h1 h2
      simp [this.1, this.2]
  have iteratedExponentialAckBound := finsum_pred_eq_sum_indicator s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hWitness h => h (hout v hWitness).2.2
  have EB := finsum_pred_eq_sum_indicator s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v hWitness => by simp [(hout v hWitness).1]
  have hPairAux2 := finsum_eq_sum_of_zero_outside2 s
    (fun v => ((max 0 (projectiveVanishingOrder v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hWitness => by
      simp [(order_zero_iff_valuation_eq_one hj).2 (hout v hWitness).1]
  have hSumJSub := finsum_eq_sum_of_zero_outside2 s
    (fun v => ((max 0 (projectiveVanishingOrder v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hWitness => by
      simp [(order_zero_iff_valuation_eq_one hj').2 (hout v hWitness).2.1]
  have hLocalBound24 := finsum_eq_sum_of_zero_outside2 s
    (fun v => (localOrderWeight (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v hWitness => by
      obtain ⟨h1, h2, h3⟩ := hout v hWitness
      have ha := (order_zero_iff_valuation_eq_one hj).2 h1
      have hb := (order_zero_iff_valuation_eq_one hj').2 h2
      have : localOrderWeight (6 * p) k j v = 0 := by
        unfold localOrderWeight
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [orderWeight]
      simp [this]
  obtain ⟨hJMem2, hsub, hM⟩ := hProductAux5 F j (6 * p) (by omega)
  obtain ⟨hJPrimeMem, -, -⟩ := hProductAux5 F (j - 1728) 1 le_rfl
  unfold logDenominatorRadical at hUpperEstimate
  rw [iteratedExponentialAckBound] at hM
  rw [EB] at hUpperEstimate
  rw [hPairAux2] at hJMem2
  rw [hSumJSub] at hJPrimeMem
  rw [hLocalBound24] at hAux5
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    scaled_j_local_radical_le v hj hj' (m := 6 * p) (k := k) (valuation_1728_eq_one_of_six_mul hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hSixP : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have h6 : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hConst3456 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [hSixP] at hM
  unfold logarithmicRadical2
  rw [hCastNonneg2, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have hAux := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at hAux
  linarith

end ArithmeticCore.ExtendedVars.RationalPlaces
