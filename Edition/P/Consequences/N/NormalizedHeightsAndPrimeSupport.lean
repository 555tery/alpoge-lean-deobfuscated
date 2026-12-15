/- Reading edition
Establishes arithmetic inequalities for normalized logarithmic heights and bounds the
normalized sum of log norms of primes where a valuation differs from one by twice the
height.
-/

module
public import P.Consequences.U.UniformAbcDiophantineConsequences

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain StatementData

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_rat_cast_pos2 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

@[simp] theorem ht_zero : ht (0 : F) = 0 := by
  simp [ht]

@[simp] theorem ht_one : ht (1 : F) = 0 := by
  simp [ht]

@[simp] theorem ht_inv (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

@[simp] theorem ht_neg (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv y]
  exact ht_mul_le x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrank_rat_cast_pos2 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_sub_le (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← ht_neg y]
  exact ht_add_le x (-y)

private lemma finite_place_intCast_le_one (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n

theorem ht_intCast2 (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact finite_place_intCast_le_one w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrank_rat_cast_pos2.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]

theorem normalized_log_norm_nonneg (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ normalizedLogNormSum S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem normalized_log_norm_mono {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    normalizedLogNormSum S ≤ normalizedLogNormSum T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

open Classical in
theorem normalized_log_norm_union_le (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    normalizedLogNormSum (S ∪ T) ≤ normalizedLogNormSum S + normalizedLogNormSum T := by
  rw [normalizedLogNormSum, normalizedLogNormSum, normalizedLogNormSum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)

open Classical in
noncomputable def valuationSupport (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅

private lemma finite_place_eq_valuation_toNNReal (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

private lemma finite_place_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [finite_place_eq_valuation_toNNReal, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

private lemma finite_place_mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h

private lemma finite_place_ne_one_finite {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) finite_place_mk_injective.injOn (FinitePlace.hasFiniteMulSupport hx)

private lemma finite_set_of_valuation_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, finite_place_eq_one_iff] using finite_place_ne_one_finite hx

theorem mem_valuationSupport_iff {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ valuationSupport x ↔ v.valuation F x ≠ 1 := by
  simp only [valuationSupport, finite_set_of_valuation_ne_one hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma exists_finite_place_nat_lt_one (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using finite_place_intCast_le_one w p) (h w)
  have hProdAbsOne := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at hProdAbsOne
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at hProdAbsOne
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith

private lemma infinite_height_one_spectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ exists_finite_place_nat_lt_one (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra hNonzero
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ hNonzero (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finite_place_intCast_le_one _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finite_place_intCast_le_one _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key

private lemma valuationSupport_zero : valuationSupport (0 : F) = ∅ := by
  have := infinite_height_one_spectrum (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [valuationSupport, hinf, ↓reduceDIte]

private lemma le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

private lemma toNNReal_exp_eq_zpow {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma mul_log_norm_le_posLog_inv {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hWitness : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [finite_place_eq_valuation_toNNReal]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hWitness
    rw [toNNReal_exp_eq_zpow] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have hNormPowPos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have hNormPowLe : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha hNormPowPos).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log hNormPowPos hNormPowLe).trans (le_max_right _ _)

private lemma sum_finite_posLog_le_logHeight (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := finite_place_ne_one_finite hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v hWitness
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact hWitness (by simp only [h1, Real.posLog_one])
  have hFinsumEq : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := hFinsumEq.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem mul_normalized_log_norm_le_ht {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * normalizedLogNormSum T ≤ ht x := by
  rw [normalizedLogNormSum, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v hWitness ↦ mul_log_norm_le_posLog_inv hx v m (hT v hWitness)).trans
    (sum_finite_posLog_le_logHeight x⁻¹ (inv_ne_zero hx) T)

theorem support_log_norm_le_twice_ht (x : F) : normalizedLogNormSum (valuationSupport x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuationSupport_zero, normalizedLogNormSum]
  set Z := (valuationSupport x).filter (fun v ↦ v.valuation F x < 1)
  set P := (valuationSupport x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have hHeightGe : (1 : ℕ) * normalizedLogNormSum Z ≤ ht x := by
    refine mul_normalized_log_norm_le_ht hx Z 1 fun v hWitness ↦ ?_
    exact le_exp_neg_one_of_lt_one (by simpa using hx) (Finset.mem_filter.mp hWitness).2
  have hP : (1 : ℕ) * normalizedLogNormSum P ≤ ht x⁻¹ := by
    refine mul_normalized_log_norm_le_ht (inv_ne_zero hx) P 1 fun v hWitness ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hWitness
    have hNonzero := (mem_valuationSupport_iff hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hNonzero)
    refine le_exp_neg_one_of_lt_one (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [ht_inv] at hP
  have hu := normalized_log_norm_union_le Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at hHeightGe hP
  linarith

theorem IsSIntegral.of_pow2 {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : IsSIntegral S (y ^ n)) : IsSIntegral S y := by
  intro v hWitness
  have := h v hWitness
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this

end ArithmeticResults
