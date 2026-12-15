/- Reading edition
Combines number field height inequalities, preservation of primitivity under extension,
and weighted polynomial scaling to derive a cone estimate from the supplied bounds.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions
import P.Arithmetic.N.NumberFieldHeightUnderExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma log_height_pair_eq_log_height_one {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

private lemma normalized_pair_height_algebra_map {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L'), algebraMap L L' x] / finrank ℚ L' =
      logHeight ![(1 : L), x] / finrank ℚ L := by
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hWitness : algebraMap L L' ∘ ![(1 : L), x] = ![(1 : L'), algebraMap L L' x] := by
    funext i
    fin_cases i <;> simp
  have h := ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map (L' := L') ![(1 : L), x]
  rw [hWitness] at h
  have hDegPos15 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have he : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  rw [h, ← Module.finrank_mul_finrank ℚ L L']
  push_cast
  field_simp

private lemma log_height_pair_mul_le {K : Type} [Field K] [NumberField K] (x y : K) :
    logHeight ![(1 : K), x * y] ≤ logHeight ![(1 : K), x] + logHeight ![(1 : K), y] := by
  simp only [log_height_pair_eq_log_height_one]
  exact logHeight₁_mul_le x y

private lemma log_height_pair_pow {K : Type} [Field K] [NumberField K] (x : K) (m : ℕ) :
    logHeight ![(1 : K), x ^ m] = m * logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq_log_height_one]
  exact logHeight₁_pow x m

private lemma log_height_pair_inv {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x⁻¹] = logHeight ![(1 : K), x] := by
  simp only [log_height_pair_eq_log_height_one]
  exact logHeight₁_inv x

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma abs_val_int_cast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self m

private lemma abs_val_prod_pow_le_prod_pow [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma abv_aeval_le_coeffAbsSum_mul2 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (abs_val_int_cast_le v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma nonarch_abv_aeval_le {v : AbsoluteValue K ℝ} (hWitness : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine hWitness.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    hWitness.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section Lemmas6

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma nonarch_abs_val_family_of_ne_zero {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_)
      (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma logHeight_le_of_sup_bound {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hArchBound8 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have hxSupport := nonarch_abs_val_family_of_ne_zero hx
  have hzSupport := nonarch_abs_val_family_of_ne_zero hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v hWitness => Real.iSup_le (hArchBound8 v hWitness) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow hxSupport]
    exact finprod_le_finprod₀ hzSupport (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (hxSupport.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end Lemmas6

private lemma log_height_option_le_sum {K : Type} [Field K] [NumberField K] {σ : Type} [Fintype σ]
    (x : σ → K) :
    logHeight (fun o : Option σ => o.elim 1 x) ≤ ∑ i, logHeight ![(1 : K), x i] := by
  classical
  let f : Option σ → σ → Fin 2 := fun o a => o.elim 0 fun i => if a = i then 1 else 0
  have hY : (fun o : Option σ => o.elim 1 x) =
      (fun I : σ → Fin 2 => ∏ a, ![(1 : K), x a] (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, f]
      rw [Finset.prod_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
  rw [hY]
  refine (logHeight_comp_le _ _).trans (le_of_eq ?_)
  exact logHeight_fun_prod_eq (x := fun a => ![(1 : K), x a]) fun a h => by
    simpa using congr_fun h 0

private lemma exists_polynomial_height_bound2 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Type) [Field K] [NumberField K] (x : σ → K),
      logHeight ![(1 : K), aeval x P] ≤
        finrank ℚ K * B + P.totalDegree * ∑ i, logHeight ![(1 : K), x i] := by
  classical
  set A : ℝ := ∑ d ∈ P.support, |(P.coeff d : ℝ)| with hA
  have hANonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set B : ℝ := 1 + A with hB
  have hB1 : 1 ≤ B := by linarith
  refine ⟨Real.log B, Real.log_nonneg hB1, fun K _ _ x => ?_⟩
  set X : Option σ → K := fun o => o.elim 1 x with hX
  have hXNe7 : X ≠ 0 := fun h => one_ne_zero (congr_fun h none)
  set N := P.totalDegree
  have hM : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (X o) := fun v =>
    le_trans (by simp [X]) (Finite.le_ciSup (fun o => v (X o)) none)
  have hmono : ∀ v : AbsoluteValue K ℝ, ∀ d ∈ P.support,
      v (∏ i ∈ d.support, x i ^ d i) ≤ (⨆ o, v (X o)) ^ N := by
    intro v d hd
    have hM1 := hM v
    have hρ : ∀ i, v (x i) ≤ ⨆ o, v (X o) := fun i =>
      Finite.le_ciSup (fun o => v (X o)) (some i)
    refine (abs_val_prod_pow_le_prod_pow v hρ d).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hM1 ?_
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have hArchBound8 : ∀ v ∈ AdmissibleAbsValues.archAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ B * (⨆ o, v (X o)) ^ N := by
    intro v _ j
    have hM1 := hM v
    have hOneLePow : 1 ≤ (⨆ o, v (X o)) ^ N := one_le_pow₀ hM1
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine (abv_aeval_le_coeffAbsSum_mul2 v P x (hmono v)).trans ?_
      gcongr
      linarith
  have hnon : ∀ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := K), ∀ j,
      v (![(1 : K), aeval x P] j) ≤ (⨆ o, v (X o)) ^ N := by
    intro v hWitness j
    have hM1 := hM v
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_one]
      exact one_le_pow₀ hM1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact nonarch_abv_aeval_le (AdmissibleAbsValues.isNonarchimedean v hWitness) P x
        (pow_nonneg (zero_le_one.trans hM1) _) (hmono v)
  have h := logHeight_le_of_sup_bound hXNe7 ![(1 : K), aeval x P] N hB1 hArchBound8 hnon
  rw [totalWeight_eq_finrank] at h
  have hl : logHeight ![(1 : K), aeval x P] ≤ finrank ℚ K * Real.log B + N * logHeight X := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
    calc _ ≤ Real.log (B ^ finrank ℚ K * mulHeight X ^ N) := Real.log_le_log (mulHeight_pos _) h
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hX' := log_height_option_le_sum x
  exact hl.trans (by gcongr)

private lemma valuation_le_one_of_is_integral10 {K : Type} [Field K] [NumberField K]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K} (hx : IsIntegral ℤ x) :
    w.valuation K x ≤ 1 :=
  w.valuation_le_one (K := K) (⟨x, hx⟩ : 𝓞 K)

private lemma primitive_at_prime_algebra_map {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {ι : Type} {q : ℕ} (hq : q.Prime) (u : ι → L)
    (hint : ∀ a, IsIntegral ℤ (u a))
    (hprim : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
      ∃ a, w.valuation L (u a) = 1)
    (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 L')) (hw' : (q : 𝓞 L') ∈ w'.asIdeal) :
    ∃ a, w'.valuation L' (algebraMap L L' (u a)) = 1 := by
  let φ : 𝓞 L →+* 𝓞 L' := algebraMap (𝓞 L) (𝓞 L')
  have hcoe : ∀ r : 𝓞 L, algebraMap (𝓞 L') L' (φ r) = algebraMap L L' (algebraMap (𝓞 L) L r) :=
    fun r => rfl
  have hqNe : (q : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmem : (q : 𝓞 L) ∈ w'.asIdeal.comap φ := by
    rw [Ideal.mem_comap, map_natCast]
    exact hw'
  have := w'.isPrime
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨w'.asIdeal.comap φ, inferInstance, fun h => hqNe (by rw [h] at hmem; simpa using hmem)⟩
  obtain ⟨a, ha⟩ := hprim w hmem
  refine ⟨a, ?_⟩
  let r : 𝓞 L := ⟨u a, (mem_integralClosure_iff ℤ L).mpr (hint a)⟩
  have hr : u a = algebraMap (𝓞 L) L r := rfl
  rw [hr, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem] at ha
  rw [hr, ← hcoe, IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact ha

private lemma log_abs_discr_nonneg45 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

private lemma sum_log_prime_subtype (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ q ∈ (S.subtype Nat.Prime : Finset Nat.Primes), Real.log ((q : ℕ) : ℝ) =
      ∑ q ∈ S, Real.log (q : ℝ) := by
  rw [Finset.sum_subtype_eq_sum_filter (f := fun q : ℕ => Real.log (q : ℝ)),
    Finset.filter_true_of_mem hS]

private lemma aeval_weighted_homogeneous_scale {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {n : ℕ} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w n) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = n := hφ (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  have he : ∑ i ∈ d.support, w i * d i = ∑ i ∈ d.support, d i • w i :=
    Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.mul_comm]
  rw [he]
  ring

private lemma cone_inner_variables_scale (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.scaledCoordinates s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) := by
  have h : 𝒞.scaledCoordinates s t y =
      fun v => algebraMap L L' s ^ 𝒞.lossWeight v * 𝒞.combineConeCoordinates t y v := by
    funext v
    rcases v with a | j
    · simp [Cone.scaledCoordinates, Cone.combineConeCoordinates, Cone.lossWeight, map_mul]
    · simp [Cone.scaledCoordinates, Cone.combineConeCoordinates, Cone.lossWeight]
  rw [h]
  exact aeval_weighted_homogeneous_scale (𝒞.weightedHomogeneous f) _ _

private lemma normalized_height_le_of_bounds {h C X Y Z d a E Λ : ℝ} (hd : 0 < d) (hXNe7 : 0 ≤ X)
    (hYNonneg : 0 ≤ Y) (hLogSumAddOneNonneg : 0 ≤ Z) (hh : h ≤ C * (X + Y + d * Z)) (hX : X / d ≤ a * Λ)
    (hY : Y / d ≤ E * Λ) (hDataZ : Z ≤ E * Λ) : h / d ≤ |C| * (a + 2 * E) * Λ := by
  have h1 : h ≤ |C| * (X + Y + d * Z) :=
    hh.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have e : X + Y + d * Z = d * (X / d + Y / d + Z) := by field_simp
  rw [e] at h1
  have h2 : h / d ≤ |C| * (X / d + Y / d + Z) := by
    rw [div_le_iff₀ hd]
    linarith
  calc h / d ≤ |C| * (X / d + Y / d + Z) := h2
    _ ≤ |C| * (a * Λ + E * Λ + E * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    _ = |C| * (a + 2 * E) * Λ := by ring

private lemma normalized_sum_le_card_mul {ι : Type} [Fintype ι] {h : ι → ℝ} {d M : ℝ}
    (hb : ∀ i, h i / d ≤ M) : (∑ i, h i) / d ≤ Fintype.card ι * M := by
  rw [Finset.sum_div]
  calc ∑ i, h i / d ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i _ => hb i
    _ = Fintype.card ι * M := by simp

theorem cone_estimate_of_height_bounds : LocalChartFromEstimates := by
  intro hSpecial9 hThetaBound10 hPhiBound6 hLogSBound hDBound15 𝒞 g d K C₀ a₀ α
  obtain ⟨c₀, hc0Spec, hc₀, hSpecial9⟩ := hSpecial9 d
  obtain ⟨thetaConst, hThetaConst⟩ := hThetaBound10 d 𝒞.θ
  obtain ⟨sizeConst, hSizeConst⟩ := hThetaBound10 d 𝒞.Φ
  obtain ⟨boxBound, hB⟩ := hPhiBound6 d g 𝒞.Φ
  obtain ⟨_, hCurve⟩ := hLogSBound 𝒞
  obtain ⟨derivConst, hD⟩ := hDBound15 𝒞 d
  choose heightConst4 hSumNonneg12 hHeightBound54 using fun f => exists_polynomial_height_bound2 (𝒞.W f)
  obtain ⟨E, hENonneg, hKLeE, hC0LeE⟩ : ∃ E : ℝ, 0 ≤ E ∧ K + |derivConst| ≤ E ∧ C₀ + 1 ≤ E :=
    ⟨|K| + |derivConst| + |C₀| + 1, by positivity, by linarith [le_abs_self K, abs_nonneg C₀],
      by linarith [le_abs_self C₀, abs_nonneg K, abs_nonneg derivConst]⟩
  have hWtLeSum : ∀ j, (𝒞.wt j : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := fun j =>
    (Finset.single_le_sum (f := fun j => (𝒞.wt j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hOneLeWeightSum : (1 : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hN : ∀ f, ((𝒞.W f).totalDegree : ℝ) ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := fun f =>
    Finset.single_le_sum (f := fun f => ((𝒞.W f).totalDegree : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ f)
  have hDegSumNonneg : 0 ≤ ∑ f, ((𝒞.W f).totalDegree : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hLeSum2 : ∀ f, heightConst4 f ≤ ∑ f, heightConst4 f := fun f =>
    Finset.single_le_sum (f := heightConst4) (fun f _ => hSumNonneg12 f) (Finset.mem_univ f)
  have hTotalNonneg2 : 0 ≤ ∑ f, heightConst4 f := Finset.sum_nonneg fun f _ => hSumNonneg12 f
  obtain ⟨pointConst, hPointConstEq, hPointConstNonneg⟩ : ∃ pointConst : ℝ, pointConst = |hc0Spec| * (0 + 2 * E) ∧ 0 ≤ pointConst :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (by linarith)⟩
  obtain ⟨approxConst, hApproxEq, hApproxNonneg⟩ : ∃ approxConst : ℝ, approxConst = |thetaConst| * (Fintype.card 𝒞.θ * |C₀| + 2 * E) ∧ 0 ≤ approxConst :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (by positivity) (by linarith))⟩
  obtain ⟨tailConst, hTailEq, hTailNonneg⟩ : ∃ tailConst : ℝ, tailConst = (1 + ∑ j, (𝒞.wt j : ℝ)) * approxConst + |C₀| ∧ 0 ≤ tailConst :=
    ⟨_, rfl, add_nonneg (mul_nonneg (by linarith) hApproxNonneg) (abs_nonneg _)⟩
  obtain ⟨curveConst, hCurveEq, hCurveNonneg⟩ : ∃ curveConst : ℝ, curveConst = ∑ f, heightConst4 f +
      (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * tailConst) ∧ 0 ≤ curveConst :=
    ⟨_, rfl, add_nonneg hTotalNonneg2 (mul_nonneg hDegSumNonneg (mul_nonneg (Nat.cast_nonneg _) hTailNonneg))⟩
  obtain ⟨coordConst, hCs, hCoordNonneg⟩ : ∃ coordConst : ℝ, coordConst = |sizeConst| * (Fintype.card 𝒞.Φ * curveConst + 2 * E) ∧ 0 ≤ coordConst :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hCurveNonneg)
      (by linarith))⟩
  obtain ⟨CA, hCA, hCANonneg⟩ : ∃ CA : ℝ, CA = |boxBound| * (Fintype.card 𝒞.Φ * (coordConst + curveConst) + 2 * E) ∧
      0 ≤ CA :=
    ⟨_, rfl, mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg hCoordNonneg hCurveNonneg)) (by linarith))⟩
  refine ⟨c₀, pointConst + approxConst + tailConst + coordConst + CA, hc₀, ?_⟩
  intro L L' _ _ _ _ _ t y D n S hGood hvalid _ hPoint4 hSp _ hSumAux5
  obtain ⟨hdeg, hgen, hrel, -, hPos12, ⟨f₀, hf₀⟩, hdisc⟩ := hGood
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have hIndexJ : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, normalizedLogHeight3 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at hPoint4 hSumAux5 hdisc ⊢
  have hLambdaLower : 1 ≤ Λ := by linarith
  have hLambdaNonneg : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have hRankL : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) hdeg
  have hDegPos15 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hDegPosExt : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have hDiscrNonneg := log_abs_discr_nonneg45 L
  have hDiscrNonnegB := log_abs_discr_nonneg45 L'
  have hXBound5 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg derivConst]) hLambdaNonneg)
  have hES : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right hC0LeE hLambdaNonneg
    nlinarith
  have hNormalizedDiscrBound : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' hdeg t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold normalizedLogHeight3
      field_simp
    have hFinite : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have heBound2 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg hDegPos15.le hLambdaNonneg
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hDegPos15).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self derivConst) P
    have hLeMulOne := le_mul_of_one_le_right (mul_nonneg (abs_nonneg derivConst) P) heBound2
    have hFamily7 := mul_le_mul_of_nonneg_right hKLeE (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ hDegPosExt, hFinite]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have hPrimeLogSum : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact sum_log_prime_subtype S hSp
  have hPrimeMem2 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have hLogSumAddOneNonneg : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, hThetaGen, -, hThetaBound, hThetaHeight⟩ := hSpecial9 L hRankL S'
  obtain ⟨θ', hThetaGen2, -, hThetaBound2, hThetaHeight2⟩ := hSpecial9 L' hdeg S'
  rw [hPrimeLogSum] at hThetaHeight hThetaHeight2
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs hPos12) (congr_fun h a₀)
  obtain ⟨l, hLowerBound, hLintegral, hLocalL, hlh⟩ := hThetaConst L hRankL (fun a => D.s * t a) hu S'
  rw [hPrimeLogSum] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using hLintegral a
  set x := 𝒞.scaledCoordinates (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, cone_inner_variables_scale, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero hLowerBound hDs)))
  obtain ⟨σ, hSigma, hPowerIntegral, hLocalSigma, hSigmaHalf⟩ := hSizeConst L' hdeg _ hWx S'
  rw [hPrimeLogSum] at hSigmaHalf
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [hSigma] using this
  obtain ⟨A, hSumEstimate2, hAint, hAH⟩ := hB L' hdeg _ S' hω hPowerIntegral hLocalSigma
  rw [hPrimeLogSum] at hAH
  have hLogS : logHeight ![(1 : L), l] / finrank ℚ L ≤ approxConst * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ |C₀| * Λ := fun a => by
      rw [← normalized_pair_height_algebra_map (L' := L')]
      exact (hPoint4 (Sum.inl a)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLambdaNonneg)
    have hX := normalized_sum_le_card_mul hb
    have h := normalized_height_le_of_bounds hDegPos15 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) hDiscrNonneg
      hLogSumAddOneNonneg hlh (a := Fintype.card 𝒞.θ * |C₀|) (by linarith) hXBound5 hES
    rw [hApproxEq]
    exact h
  have hNonarchEntry : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ approxConst * Λ := by
    rw [normalized_pair_height_algebra_map]
    exact hLogS
  have hNormalizedHeightBound : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ tailConst * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.lossWeight v * D.trivialAbelianVariety t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.scaledCoordinates, AuxiliaryPointData.trivialAbelianVariety, Cone.lossWeight, mul_pow, mul_assoc]
    have hw : (𝒞.lossWeight v : ℝ) ≤ 1 + ∑ j, (𝒞.wt j : ℝ) := by
      rcases v with a | j
      · simpa [Cone.lossWeight] using hOneLeWeightSum
      · simpa [Cone.lossWeight] using hWtLeSum j
    have h1 := log_height_pair_mul_le (algebraMap L L' l ^ 𝒞.lossWeight v) (D.trivialAbelianVariety t y v)
    rw [log_height_pair_pow] at h1
    have h2 := (div_le_iff₀ hDegPosExt).mp (hPoint4 v)
    have pairedRowProduct := mul_le_mul_of_nonneg_left ((div_le_iff₀ hDegPosExt).mp hNonarchEntry)
      (Nat.cast_nonneg (𝒞.lossWeight v))
    have BinaryField := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg hApproxNonneg hLambdaNonneg) hDegPosExt.le)
    have hMulLe := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) hLambdaNonneg)
      hDegPosExt.le
    rw [e, div_le_iff₀ hDegPosExt, hTailEq]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ curveConst * Λ := fun f => by
    have h := hHeightBound54 f L' x
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (tailConst * Λ) * finrank ℚ L' := by
      have := normalized_sum_le_card_mul (d := (finrank ℚ L' : ℝ)) hNormalizedHeightBound
      rwa [div_le_iff₀ hDegPosExt] at this
    have hOneLe11 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        (∑ f, ((𝒞.W f).totalDegree : ℝ)) * (Fintype.card (𝒞.θ ⊕ 𝒞.η) * (tailConst * Λ) * finrank ℚ L') :=
      mul_le_mul (hN f) hs (Finset.sum_nonneg fun v _ => logHeight_nonneg _) hDegSumNonneg
    have G2 : (finrank ℚ L' : ℝ) * heightConst4 f ≤ finrank ℚ L' * ((∑ f, heightConst4 f) * Λ) :=
      mul_le_mul_of_nonneg_left ((hLeSum2 f).trans (le_mul_of_one_le_right hTotalNonneg2 hLambdaLower)) hDegPosExt.le
    rw [div_le_iff₀ hDegPosExt, hCurveEq]
    linarith
  have hLeS : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ coordConst * Λ := by
    have hX := normalized_sum_le_card_mul hW
    have h := normalized_height_le_of_bounds hDegPosExt (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hDiscrNonnegB
      hLogSumAddOneNonneg hSigmaHalf (a := Fintype.card 𝒞.Φ * curveConst) (by linarith) hNormalizedDiscrBound hES
    rw [hCs]
    exact h
  have hIntegralAux4 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (coordConst + curveConst) * Λ := fun f => by
    have h1 := log_height_pair_mul_le σ (aeval x (𝒞.W f))
    have h2 := hLeS
    have h3 := hW f
    rw [div_le_iff₀ hDegPosExt] at h2 h3 ⊢
    linarith
  have hAEstimate : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := normalized_sum_le_card_mul hIntegralAux4
    have h := normalized_height_le_of_bounds hDegPosExt (Finset.sum_nonneg fun f _ => logHeight_nonneg _) hDiscrNonnegB
      hLogSumAddOneNonneg (hAH f) (a := Fintype.card 𝒞.Φ * (coordConst + curveConst)) (by linarith) hNormalizedDiscrBound hES
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ pointConst + approxConst + tailConst + coordConst + CA → c * Λ ≤ (pointConst + approxConst + tailConst + coordConst + CA) * Λ :=
    fun hc => mul_le_mul_of_nonneg_right hc hLambdaNonneg
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨hThetaGen2, hThetaGen, mul_ne_zero hLowerBound hDs, inv_ne_zero hSigma, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => hThetaBound _ (hPrimeMem2 q hq)⟩, ⟨θ', rfl, fun q hq => hThetaBound2 _ (hPrimeMem2 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hSumEstimate2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => valuation_le_one_of_is_integral10 w ((hsS a).algebraMap), ?_⟩
    exact primitive_at_prime_algebra_map (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (hLocalL _ (hPrimeMem2 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact valuation_le_one_of_is_integral10 w ((hCurve L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (hPrimeMem2 q hq) w hw
  · intro w hw
    have hOmegaEq : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : AuxiliaryPointData 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, AuxiliaryPointData.omega, AuxiliaryPointData.trivialAbelianVariety, div_inv_eq_mul, mul_comm]
    simp only [hOmegaEq]
    exact ⟨fun f => valuation_le_one_of_is_integral10 w (hPowerIntegral f), hLocalSigma _ (hPrimeMem2 q hq) w hw⟩
  · have h := normalized_height_le_of_bounds hDegPosExt le_rfl hDiscrNonnegB hLogSumAddOneNonneg (X := 0) (C := hc0Spec) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ hc0Spec * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hThetaHeight2)
      (by simp) hNormalizedDiscrBound hES
    rw [← hPointConstEq] at h
    exact h.trans (hle (by linarith))
  · have h := normalized_height_le_of_bounds hDegPos15 le_rfl hDiscrNonneg hLogSumAddOneNonneg (X := 0) (C := hc0Spec) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ hc0Spec * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact hThetaHeight)
      (by simp) hXBound5 hES
    rw [← hPointConstEq] at h
    exact h.trans (hle (by linarith))
  · show logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact hLogS.trans (hle (by linarith))
  · exact fun v => (hNormalizedHeightBound v).trans (hle (by linarith))
  · show logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [log_height_pair_inv]
    exact hLeS.trans (hle (by linarith))
  · exact fun f => (hAEstimate f).trans (hle (by linarith))

end ArithmeticCore.AbelianHeights2
