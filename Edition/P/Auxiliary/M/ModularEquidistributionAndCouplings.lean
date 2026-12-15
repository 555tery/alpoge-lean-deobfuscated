/- Reading edition
Relates total variation of integer families reduced modulo prime powers to coupling
mismatch probabilities, introduces surjective elementary row operations, and proves
asymptotic comparisons along the prime-indexed filter.
-/

module

public import P.Auxiliary.T.TotalVariationToolsForLevels
public import P.Auxiliary.P.PrimeWindowFilterAndProductPacking

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution
open GrowthScale

section Index
variable {σ : Type} [Fintype σ]

theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := measureReal_mono fun ω => h ω

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg

theorem tv_mod_le {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % Q α) (Measure.pi fun α => uniformMod (Q α)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω) p + totalVariationDistance (p.map fun x α =>
          x α % Q α) (Measure.pi fun α => uniformMod (Q α)) := by
  have := fun α => isProbabilityMeasure_uniformMod (hQ α)
  exact (total_variation_triangle _ _ _).trans (add_le_add (tv_map_le (PrimeCoordinates.Loc.stack l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem map_val_eq_uniform {E : SampleDomain → σ → ZMod q} (h : Uniform2 E) :
    pairConsistencyIndicator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => uniformMod q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := isProbabilityMeasure_uniformMod (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_of_local l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases hBounds2 : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hBounds2 α).1 (hBounds2 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hBounds2]
  · obtain ⟨α, hα⟩ := not_forall.1 hBounds2
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem tv_mod_le_prob_ne {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → SampleDomain →
    ZMod q} (h : Uniform2 fun ω α => E α ω) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q) ≤
      prob fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← map_val_eq_uniform h]
  refine (total_variation_le_disagreement ((PrimeCoordinates.Loc.stack l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hNonzero => hcon ⟨α, hNonzero⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem exists_uniform_coupling {Z : σ → SampleDomain → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → SampleDomain → ZMod q,
    (Uniform2 fun ω α => E α ω) ∧ (prob fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q) := by
  obtain ⟨E₀, -, -, hFamilySpec, -⟩ := PrimeCoordinates.exists_disjoint_uniform_copy (σ → ZMod q) ∅
  have hCastLoc : Loc fun ω α => (Z α ω : ZMod q) := (PrimeCoordinates.Loc.stack l).comp fun x α => (x α : ZMod q)
  have hModLoc : Loc fun ω α => Z α ω % (q : ℤ) := (PrimeCoordinates.Loc.stack l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := hFamilySpec.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := hFamilySpec.1
  obtain ⟨I', hI'⟩ := hCastLoc
  obtain ⟨g, -, hg⟩ := PrimeCoordinates.exists_renaming_mismatch_le (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniformMod q)) fun A => by
      rw [← map_val_eq_uniform hFamilySpec, total_variation_symm]
      have h := (abs_sub_le_iff.1 (abs_sub_le_total_variation (pairConsistencyIndicator.map fun ω α => ((E₀ ω α).val : ℤ))
        (pairConsistencyIndicator.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_of_local lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_of_local hModLoc) MeasurableSet.of_discrete] at h
      simpa [prob] using h
  exact ⟨fun α ω => rename2 g E₀ ω α, hFamilySpec.rename2 g, (prob_mono fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def rowOp [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem rowOp_surjective [DecidableEq σ] {α γ : σ} (hNonzero : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (rowOp α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [rowOp, hδ, hNonzero.symm, ← mul_assoc, hb']
  · simp [rowOp, hδ]

end Hom

variable {R : GrowthScale} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eventually_prime : ∀ᶠ p in R.primeDensityFilter, p.2.Prime := by
  filter_upwards [R.eventually_mem_primeWindow, R.tendsto_fst_primeFilter.eventually
      (tendsto_scale_atTop.eventually_ge_atTop 1)] with p h hIndexJ
  exact (R.mem_coefficient_window_iff h hIndexJ).1

theorem isBigO_primes_iff {f g : ℕ × ℕ → ℝ} :
    f =O[R.primeDensityFilter] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.indexedPrimeFilter] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.eventually_primesFilter_iff]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, eventually_prime] with p hp hP using hp hP

theorem equidist_iff {Z : σ → IntegerProcess} : R.UniformPrimePowerResidues Z ↔
    (fun p : ℕ × Nat.Primes => totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => uniformMod (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.indexedPrimeFilter] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact isBigO_primes_iff

theorem eventually_J_mul_pow_le_exp : ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) :
    ℝ) ≤ Real.exp (R.logSquaredScale p.1) := by
  rw [R.eventually_primesFilter_iff]
  have hLogBound28 := (Real.tendsto_log_atTop.comp (tendsto_scale_atTop (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.eventually_mem_primeWindow, R.tendsto_fst_primeFilter.eventually
      (tendsto_scale_atTop.eventually_ge_atTop 2), R.tendsto_fst_primeFilter.eventually hLogBound28]
    with p h hIndexJ hl _
  have hP := (R.mem_coefficient_window_iff h (by linarith)).2.2.1
  have hJPos : 0 < R.J p.1 := by linarith
  have hSndLeJPow : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have hLogJNonneg : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log hJPos]
        ring
    _ ≤ Real.exp (R.logSquaredScale p.1) := by
        rw [logSquaredScale, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hLogJNonneg)

theorem eventually_J_mul_le_exp {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ :
    R.ExpBounded (constantLift Q))
    (h : R.budget (fun i => Real.log (Q i)) < R.budget z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have hLogBound28 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_scale_atTop
  have h₁ := hLogBound28.add hQ.tendsto_log_div.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto_pairing h, eventually_J_pos] with i hi hIndexJ
  have hQiPos : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hIndexJ, ← Real.log_mul hIndexJ.ne' hQiPos.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hIndexJ hQiPos)).1 hi).le

theorem eventually_isUnit_mod {u : IntegerSequence} (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.eventually_primes_not_dvd u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem tags_map_surjective [DecidableEq σ] [DecidableEq τ] {Z : σ → IntegerProcess} {E} (h :
    R.PrimePowerApproximation Z E) {Z' : τ → IntegerProcess}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.indexedPrimeFilter, Function.Surjective (Φ p))
    (hDataZ : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.PrimePowerApproximation Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, isBigO_of_le2 h.2 (fun _ => prob_nonneg _) (Eventually.of_forall fun p => prob_mono fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun hNonzero => hcon ⟨α, hNonzero⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (hDataZ p ω)) β)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ModularEquidistribution
