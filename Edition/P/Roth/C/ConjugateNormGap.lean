/- Reading edition
Shows heights are invariant under field automorphisms via norm identities on ideals.
Derives that for conjugation-compatible embeddings, strictly smaller absolute values of
bounded-height numbers differ by an explicit multiplicative gap.
-/

module
public import P.Roth.T.TorusApproximationAndHeightConditions
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.H.HeightIntegerPowerScaling
import P.Roth.E.EmbeddingNormHeightLowerBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private theorem ringHom_bijective {K : Type} [Field K] [NumberField K] (τ : K →+* K) :
    Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

private theorem infinite_place_prod_ring_equiv {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (x : K) :
    ∏ w : InfinitePlace K, max (w (e x)) 1 ^ w.mult =
      ∏ w : InfinitePlace K, max (w x) 1 ^ w.mult := by
  let E : InfinitePlace K ≃ InfinitePlace K :=
    { toFun := fun w => w.comap (e : K →+* K)
      invFun := fun w => w.comap (e.symm : K →+* K)
      left_inv := fun w => InfinitePlace.ext _ _ fun y => by simp
      right_inv := fun w => InfinitePlace.ext _ _ fun y => by simp }
  refine Fintype.prod_equiv E _ _ fun w => ?_
  have hm : (w.comap (e : K →+* K)).mult = w.mult := by
    unfold InfinitePlace.mult
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mp h1) h2
    · exact absurd ((InfinitePlace.isReal_comap_iff e).mpr h2) h1
    · rfl
  change _ = max ((w.comap (e : K →+* K)) x) 1 ^ (w.comap (e : K →+* K)).mult
  rw [hm, InfinitePlace.comap_apply]
  rfl

private theorem iSup_fin_two (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  have hb : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

private theorem finite_place_prod_max_eq_abs_norm {K : Type} [Field K] [NumberField K] {x : K} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a) :
    ∏ᶠ v : FinitePlace K, max (v x) 1 =
      ((Ideal.span (Set.range ![(n : 𝓞 K), a])).absNorm : ℝ)⁻¹ /
        ∏ᶠ v : FinitePlace K, v (n : K) := by
  have hNCast2 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have haK : (a : K) ≠ 0 := by rw [← ha]; exact mul_ne_zero hNCast2 hx
  have hWitness : ∀ i, ((![(n : 𝓞 K), a] i : 𝓞 K) : K) ≠ 0 := fun i => by
    fin_cases i
    · simpa using hNCast2
    · simpa using haK
  have hNonzero : ![(n : 𝓞 K), a] ≠ 0 := fun h => hWitness 0 (by rw [h]; simp)
  have hProdBound := absNorm_mul_finprod_finitePlace_eq_one hNonzero
  have hPoint4 : ∀ v : FinitePlace K, max (v x) 1 =
      (⨆ i, v ((![(n : 𝓞 K), a] i : 𝓞 K) : K)) / v (n : K) := fun v => by
    have hpos : 0 < v (n : K) := FinitePlace.pos_iff.mpr hNCast2
    rw [iSup_fin_two, eq_div_iff hpos.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ha, map_mul]
    push_cast
    rw [mul_comm, mul_max_of_nonneg _ _ hpos.le, mul_one, max_comm]
  simp_rw [hPoint4]
  rw [finprod_div_distrib (.iSup fun i => FinitePlace.hasFiniteMulSupport (hWitness i))
    (FinitePlace.hasFiniteMulSupport hNCast2), eq_inv_of_mul_eq_one_right hProdBound]

private theorem abs_norm_span_map_ring_equiv {K : Type} [Field K] [NumberField K] (e : K ≃+* K)
    (s : Set (𝓞 K)) :
    (Ideal.span (RingOfIntegers.mapRingEquiv e '' s)).absNorm = (Ideal.span s).absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (by rw [Ideal.map_span]; rfl)).toEquiv.symm

private theorem mulHeight_ringEquiv_apply {K : Type} [Field K] [NumberField K] (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set a' : 𝓞 K := RingOfIntegers.mapRingEquiv e a
  have hScaleAux3 : (n : K) * e x = a' := by
    rw [← map_natCast e n, ← map_mul, hna]
    rfl
  have hex : e x ≠ 0 := (map_ne_zero e).mpr hx
  have hrange : Set.range ![(n : 𝓞 K), a'] =
      RingOfIntegers.mapRingEquiv e '' Set.range ![(n : 𝓞 K), a] := by
    rw [← Set.range_comp]
    congr 1
    funext i
    fin_cases i
    · simp
    · rfl
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, infinite_place_prod_ring_equiv,
    finite_place_prod_max_eq_abs_norm hex hn hScaleAux3, finite_place_prod_max_eq_abs_norm hx hn hna, hrange,
        abs_norm_span_map_ring_equiv]

private theorem height_ring_hom_invariant (hB : NormalizedHeightIdentities) {K : Type} [Field K] [NumberField K]
    (τ : K →+* K) (y : K) : scalarHeight (τ y) = scalarHeight y := by
  rw [hB.1, hB.1, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  have := mulHeight_ringEquiv_apply (RingEquiv.ofBijective τ (ringHom_bijective τ)) y
  rw [← this]
  rfl

private theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem conjugate_norm_gap : EmbeddingNormSeparation := by
  intro K _ _ σ τ hστ a b h ha hb hDegAux hBridge hlt
  have hB := normalized_log_height_identities
  have hAddBound2 := scalar_height_bounds_of_identities hB K
  have hDataZ := height_zpow_of_logHeight_bridge hB K
  have hτ : ∀ y : K, scalarHeight (τ y) = scalarHeight y := height_ring_hom_invariant hB τ
  have hinv : ∀ y : K, scalarHeight y⁻¹ = scalarHeight y := fun y => by
    have := hDataZ y (-1)
    simpa using this
  have hBase4 : scalarHeight (1 : K) = 0 := by
    have := hDataZ (1 : K) 0
    simpa using this
  have hHeightNegOne2 : scalarHeight (-1 : K) = 0 := by
    have := hDataZ (-1 : K) 2
    norm_num [hBase4] at this
    linarith
  set d : ℕ := Module.finrank ℚ K
  set x : K := a * τ a * (b * τ b)⁻¹ with hxDef
  set β : K := x + -1 with hBetaDef
  have hBetaScaleLeH : scalarHeight β ≤ 4 * h + Real.log 2 := by
    have h1 := (hAddBound2 x (-1)).2
    have h2 := (hAddBound2 (a * τ a) (b * τ b)⁻¹).1
    have h3 := (hAddBound2 a (τ a)).1
    have h4 := (hAddBound2 b (τ b)).1
    rw [hinv] at h2
    rw [hτ] at h3 h4
    rw [hHeightNegOne2] at h1
    linarith
  set A : ℝ := ‖σ a‖
  set B : ℝ := ‖σ b‖
  have hA : 0 ≤ A := norm_nonneg _
  have hBPos : 0 < B := lt_of_le_of_lt hA hlt
  have hsq : ∀ y : K, σ (y * τ y) = ((‖σ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [map_mul, hστ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hSigmaBeta2 : σ β = ((A ^ 2 / B ^ 2 - 1 : ℝ) : ℂ) := by
    rw [hBetaDef, hxDef, map_add, map_mul, map_inv₀, hsq, hsq, map_neg, map_one]
    push_cast
    ring
  have hr : A ^ 2 / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hlt hA two_ne_zero
  have hNormSigmaBeta : ‖σ β‖ = 1 - A ^ 2 / B ^ 2 := by
    rw [hSigmaBeta2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hBetaNeZero : β ≠ 0 := by
    intro h0
    have : ‖σ β‖ = 0 := by rw [h0, map_zero, norm_zero]
    linarith
  have hL := exp_neg_degree_mul_height_le_norm K σ β hBetaNeZero
  change Real.exp (-((d : ℝ) * scalarHeight β)) ≤ ‖σ β‖ at hL
  set N : ℕ := d * (4 * h + 1) with hNSpec
  have hThreePow : (3 : ℝ) ^ N = Real.exp (N * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hBeta15 : (d : ℝ) * scalarHeight β ≤ N * Real.log 3 := by
    have hLogTwo3 := Real.log_two_lt_d9
    have hLogBound9 := one_lt_log_three
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have hN : (N : ℝ) = d * (4 * h + 1) := by rw [hNSpec]; push_cast; ring
    rw [hN]
    have : scalarHeight β ≤ (4 * h + 1) * Real.log 3 := by nlinarith
    calc (d : ℝ) * scalarHeight β ≤ d * ((4 * h + 1) * Real.log 3) :=
          mul_le_mul_of_nonneg_left this hd
      _ = d * (4 * h + 1) * Real.log 3 := by ring
  have hε : 1 / (3 : ℝ) ^ N ≤ 1 - A ^ 2 / B ^ 2 := by
    rw [← hNormSigmaBeta, hThreePow, one_div, ← Real.exp_neg]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hBeta15)) hL
  set t : ℝ := 1 / (3 : ℝ) ^ N with htDef2
  have htPos : 0 < t := by positivity
  have htLower : t ≤ 1 := by
    rw [htDef2, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hA2 : A ^ 2 ≤ (1 - t) * B ^ 2 := by
    have h' : t * B ^ 2 ≤ (1 - A ^ 2 / B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg B)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)] at h'
    rw [sub_mul, one_mul]
    linarith
  have hgoal : (1 - 1 / (expHeightBound d h : ℝ)) = 1 - t / 2 := by
    rw [htDef2, expHeightBound]
    push_cast
    ring
  change A ≤ (1 - 1 / (expHeightBound d h : ℝ)) * B
  rw [hgoal]
  by_contra hcon
  push Not at hcon
  have hc : 0 ≤ (1 - t / 2) * B := by nlinarith
  nlinarith [mul_self_lt_mul_self hc hcon]

end ArithmeticCore.Roth2.Subspace2
