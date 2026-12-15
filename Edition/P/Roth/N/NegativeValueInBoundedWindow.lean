/- Reading edition
Shows that if the dominant-modulus part of an algebraic exponential sum is ever negative,
then every window of explicit length contains an index where it is quantitatively
negative.
-/

import P.Roth.P.PositivityReductionAssembly
import P.Roth.N.NormalizedNumberFieldLogHeights
import P.Roth.S.ScalarHeightProductAndSumReduction
import P.Roth.H.HeightIntegerPowerScaling
import P.Roth.E.EmbeddingNormHeightLowerBound

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 NumberField

def negativeWindowLength (n d h : ℕ) : ℕ :=
  let Lt := torsionBound2 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := nonvanishingDepth d n (2 * n) (factorialPowBound n (boxSizeBound n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (pigeonholeBound n k (3 ^ (d * (n * gridScale2 n k * hν + 1))) + 2)

def negativeDepthDenominator (n d h : ℕ) : ℕ :=
  let Lt := torsionBound2 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * nonvanishingDepth d n (2 * n) (factorialPowBound n (boxSizeBound n d hν)) hc * 3 ^ (d * h)

private theorem torusMonomial_neg {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    monomialEval x (-b) = (monomialEval x b)⁻¹ := by
  simp [monomialEval, zpow_neg, Finset.prod_inv_distrib]

private theorem torusMonomial_pow_coords {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    monomialEval (fun j => x j ^ q) b = monomialEval x b ^ q := by
  simp only [monomialEval, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem norm_torusMonomial_eq_one {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : ‖monomialEval x b‖ = 1 := by
  rw [monomialEval, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem conj_torusMonomial {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x)
    (b : Fin n → ℤ) : starRingEnd ℂ (monomialEval x b) = monomialEval x (-b) := by
  rw [torusMonomial_neg, Complex.inv_eq_conj (norm_torusMonomial_eq_one hx b)]

private theorem onTorus_pow {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x) (q : ℕ) :
    IsOnUnitTorus (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem torusMonomial_zero_extend {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    monomialEval x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      monomialEval (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold monomialEval
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sum_fin_two_mul_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem sum_add_conj_eq_two_re {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : IsOnUnitTorus x) :
    ∑ s, (a s * monomialEval x (E s) + starRingEnd ℂ (a s) * monomialEval x (-E s)) =
      ((2 * ∑ s, (a s * monomialEval x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← conj_torusMonomial hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem logHeight_mul_le3 {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a * b) ≤ scalarHeight a + scalarHeight b :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).1

private theorem logHeight_add_le2 {K : Type} [Field K] [NumberField K] (a b : K) :
    scalarHeight (a + b) ≤ scalarHeight a + scalarHeight b + Real.log 2 :=
  (scalar_height_bounds_of_identities normalized_log_height_identities K a b).2

private theorem logHeight_zpow {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    scalarHeight (a ^ i) = |(i : ℝ)| * scalarHeight a :=
  height_zpow_of_logHeight_bridge normalized_log_height_identities K a i

private theorem logHeight_pow3 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    scalarHeight (a ^ k) = k * scalarHeight a := by
  simpa using logHeight_zpow a k

private theorem logHeight_inv {K : Type} [Field K] [NumberField K] (a : K) :
    scalarHeight a⁻¹ = scalarHeight a := by
  simpa using logHeight_zpow a (-1)

private theorem logHeight_zero2 {K : Type} [Field K] [NumberField K] : scalarHeight (0 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_zero, zero_div]

private theorem logHeight_neg_one {K : Type} [Field K] [NumberField K] :
    scalarHeight (-1 : K) = 0 := by
  rw [normalized_log_height_identities.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem exp_nat_le_three_pow (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem liouville_norm_sub_one_lower {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : scalarHeight w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have hNonzero : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := exp_neg_degree_mul_height_le_norm K σ (w - 1) hNonzero
  have hh : scalarHeight (w - 1) ≤ A + Real.log 2 := by
    have h1 := logHeight_add_le2 w (-1)
    rw [← sub_eq_add_neg, logHeight_neg_one] at h1
    linarith
  rw [map_sub, map_one] at hL
  have hLogTwoLtOne : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hEvalEq6 : formHeight2 ![w - 1] = scalarHeight (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_nat_le_three_pow _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [hEvalEq6]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem pow_zpow_comm {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prod_zpow_smul_eq_zpow {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem torsion_of_mem_span_torsion {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (hWitness : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hWitness j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prod_zpow_smul_eq_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem torsion_of_zpow_torsion {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1

private theorem torusSum_conj_extension {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    laurentPolyEval
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * monomialEval x (E s) + σ (τ (c s)) * monomialEval x (-E s)) := by
  rw [laurentPolyEval, sum_fin_two_mul_split]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem window_index_upper_bound {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (hHalfBound : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (hCubeLe : L * (W + 1) ≤ Lt * (W + 1))
    (hLtLower : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem window_index_lower_bound {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem exists_negative_in_window {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (hAlpha6 : ∀ s, scalarHeight (α s) ≤ h) (hEstimate45 : ∀ s, scalarHeight (e s) ≤ h)
    (hneg : ∃ m₁, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + negativeWindowLength n (Module.finrank ℚ K) h ∧
      (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / negativeDepthDenominator n (Module.finrank ℚ K) h := by
  have hTorsionCard : TorsionOrderBoundSpec := exists_bounded_torsion_exponent
  have hHeightEstimates : MultiplicativeRelationBasisSpec :=
    small_torsion_relations_generate small_height_root_of_unity twice_degree_height_eq_abs_log_sum scalar_height_basic_facts
  have hCoreAux2 : BoundedTorusParametrization := exists_torus_multiplicative_param
  have hKW2 : QuantitativeTorusApproximation := quantitative_torus_approximation
  have hMin : TorusLaurentNegativityGapSpec := torus_exponential_sum_assembly exists_torus_minimizer_critical_eq
      exists_bounded_laurent_mul_matrix
    leading_coeff_vanishes_of_unbounded_roots charPoly_height_bound_holds root_norm_lower_bound_of_height scalar_height_basic_facts
  have hHC : BasicScalarHeightBounds := scalar_height_basic_facts
  classical
  obtain ⟨L, hLBound, hLBound3, hTorsion7⟩ := hTorsionCard K
  set Lt := torsionBound2 (Module.finrank ℚ K) with hLtDef
  set hRel11 := 2 * h * Lt with hRelDef
  set Hc := 2 * h + 2 * h * Lt + 2 with hHcDef
  set D₀ := factorialPowBound n (boxSizeBound n (Module.finrank ℚ K) hRel11) with hDZeroDef
  set δ := nonvanishingDepth (Module.finrank ℚ K) n (2 * n) D₀ Hc with hDeltaDef
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with hkDef2
  set κ := 3 ^ (Module.finrank ℚ K * (n * gridScale2 n k * hRel11 + 1)) with hKappa4
  have hSigmaAlpha : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have hTauAlpha : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have hRatioBound7 : ∀ x : K, scalarHeight (τ x) = scalarHeight x := (hHC K).2.2.2.2.1 τ
  have hhNonneg2 : ∀ x : K, 0 ≤ scalarHeight x := (hHC K).2.2.1
  have hPairNondeg : (L : ℝ) ≤ Lt := by exact_mod_cast hLBound3
  have hNotMaxIdeal : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (hTauAlpha s))
  have hSignBound : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have hSigmaMu : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hNormMu : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [hSigmaMu, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hSigmaAlpha s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (hSigmaAlpha s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [hSigmaMu, ← hm]
    field_simp
  have hMuDivPos : ∀ s, scalarHeight (μ s) ≤ 2 * h := fun s => by
    have h1 := logHeight_mul_le3 (α s) (τ (α s))⁻¹
    rw [logHeight_inv, hRatioBound7] at h1
    have := hAlpha6 s
    rw [hμs]; linarith
  have hNuBound6 : ∀ s, scalarHeight (ν s) ≤ (hRel11 : ℝ) := fun s => by
    rw [hνs, logHeight_pow3, hRelDef]
    have h1 := hMuDivPos s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right hPairNondeg (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, hbBound, hbRoot, hSpanAux8⟩ := hHeightEstimates K n ν hRel11 hSignBound hNuBound6
  have hSigmaNu : IsOnUnitTorus (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, hNormMu, one_pow]
  have hmono : ∀ c : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [monomialEval, map_prod, map_zpow₀]
  have hPower3 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, pow_zpow_comm]
  have hiff : ∀ c : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact hSpanAux8 c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, hRoot5⟩ := torsion_of_zpow_torsion (∏ j, ν j ^ c j) q hq
        (by rw [← prod_zpow_smul_eq_zpow]; exact torsion_of_mem_span_torsion ν hSignBound b hbRoot _ hmem)
      have hVanish2 := hTorsion7 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos hLBound hM, by rw [pow_mul, ← hPower3, hRoot5]⟩
      rw [hmono, hPower3, hVanish2, map_one]
  obtain ⟨hyPolar, B, y, hsn, hy, hBasisData, hRelations4, hExpand3⟩ :=
    hCoreAux2 n (fun j => σ (ν j)) hSigmaNu r (boxSizeBound n (Module.finrank ℚ K) hRel11) b hbBound hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < hyPolar then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have hEvalAux14 : ∀ (x : Fin n → ℂ) j, monomialEval x (E j) =
      monomialEval (fun i : Fin hyPolar => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact torusMonomial_zero_extend hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < hyPolar then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have hyPrimeSpec : (fun i : Fin hyPolar => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have hyPrimeUnit : IsOnUnitTorus y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < hyPolar
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have hSigmaNuEq : ∀ j, σ (ν j) = monomialEval y' (E j) := fun j => by
    rw [hEvalAux14, hyPrimeSpec]; exact hRelations4 j
  have hEBound17 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hBasisData _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ hLBound, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have hHAux4 : ∀ q, modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [modulusLayerSum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have hBezout2 : ∀ q, (modulusLayerSum (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [hHAux4]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have hOneLeH : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [hBezout2] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [modulusLayerSum, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (hSigmaAlpha s)),
      Finset.sum_empty] at h1
    simp at h1
  have hSqBound : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, scalarHeight (c s) ≤ (Hc : ℝ) := fun s => by
    have hRhoLe8 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have hLeOne : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, hHcDef]; dsimp only
    split_ifs
    · have h1 := logHeight_mul_le3 (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := logHeight_mul_le3 (e s) (α s ^ ε)
      rw [logHeight_pow3] at h1 h2
      have h3 := hMuDivPos s
      have h4 := hEstimate45 s
      have h5 := hAlpha6 s
      have h6 := hhNonneg2 (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right hLeOne h6,
        mul_le_mul_of_nonneg_right (hRhoLe8.trans hPairNondeg) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [logHeight_zero2]; positivity
  have hNormC : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((hHC K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow (Module.finrank ℚ K * Hc))
    have hdNonneg : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) hdNonneg
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨hIdem4, hee⟩ : ∃ hIdem4 : Fin (2 * n) → Fin n → ℤ, hIdem4 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hNondeg : ∀ x : Fin n → ℂ, IsOnUnitTorus x → laurentPolyEval (fun i => σ (cc i)) hIdem4 x =
      ((2 * ∑ s, (σ (c s) * monomialEval x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := torusSum_conj_extension σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (sum_add_conj_eq_two_re _ E hx)
  have hEntryBound13 : ∀ i j, |hIdem4 i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact hEBound17 _ _
    · rw [Pi.neg_apply, abs_neg]; exact hEBound17 _ _
  have hHeightCC : ∀ i, scalarHeight (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [hRatioBound7]; exact hch _
  have hyEq3 : ∀ q : ℕ, ∑ s, (σ (c s) * monomialEval (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [torusMonomial_pow_coords, ← hSigmaNuEq]
  rcases hMin K σ n (2 * n) D₀ Hc cc hIdem4 hEntryBound13 hHeightCC
      (fun x hx => by rw [hNondeg x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, hXsSpec⟩
  · exfalso
    have h1 := hpos _ (onTorus_pow hyPrimeUnit q₁)
    rw [hNondeg _ (onTorus_pow hyPrimeUnit q₁), Complex.ofReal_re, hyEq3] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * monomialEval xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := hXsSpec
    rw [hNondeg xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : IsOnUnitTorus (fun j => monomialEval xs (E j)) := fun j => norm_torusMonomial_eq_one hxs _
  have hRelation21 : ∀ c' : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c' = 1 →
      monomialEval (fun j => monomialEval xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : IsOnUnitTorus (fun i : Fin hyPolar => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := hExpand3 _ hres c' hc'
    simpa only [hEvalAux14] using h1
  have hGap : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ gridScale2 n k) →
      monomialEval (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomialEval (fun j => σ (ν j)) c' - 1‖ := by
    intro c' hCoeffNorm hNonzero
    rw [hmono] at hNonzero ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => hNonzero (by rw [h1, map_one])
    have hHtBound : scalarHeight (∏ j, ν j ^ c' j) ≤ ((n * gridScale2 n k * hRel11 : ℕ) : ℝ) := by
      refine ((hHC K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, scalarHeight (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((gridScale2 n k : ℝ) * (hRel11 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [logHeight_zpow]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ gridScale2 n k := by exact_mod_cast hCoeffNorm j
            exact mul_le_mul h1 (hNuBound6 j) (hhNonneg2 _) (Nat.cast_nonneg _)
        _ = ((n * gridScale2 n k * hRel11 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := liouville_norm_sub_one_lower σ _ hw1 _ hHtBound
    rw [hKappa4]
    push_cast
    exact h2
  have hkReal : 0 < k := by rw [hkDef2]; exact Nat.succ_pos _
  have hKappaPos : 0 < κ := by rw [hKappa4]; positivity
  obtain ⟨q, hqLower, hTwoLe7, hqz⟩ := hKW2 n (fun j => σ (ν j)) (fun j => monomialEval xs (E j))
    hSigmaNu hz hRelation21 k κ hkReal hKappaPos hGap (N₀ / (2 * L) + 1)
  have hApprox2 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * monomialEval xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * monomialEval xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hNormC s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hTailBound := (Complex.re_le_norm _).trans hApprox2
  rw [Complex.sub_re] at hTailBound
  have hDeltaNonneg : (0 : ℝ) < δ := by
    rw [hDeltaDef]; unfold nonvanishingDepth; positivity
  have hAux : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have hCast : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [hkDef2]; push_cast; ring
    rw [hCast]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have hHAux3 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * monomialEval xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have h6 : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [modulusLayerSum, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have hRAux3 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((hHC K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (exp_nat_le_three_pow (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (hAlpha6 s₀) (Nat.cast_nonneg _)
  have hOneLePow13 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have hRpowBound : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using hOneLePow13
    · simpa using hRAux3
  have hMAux6 : negativeDepthDenominator n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [hDeltaDef, hDZeroDef, hHcDef, hRelDef, hLtDef]
    simp only [negativeDepthDenominator]
  have hMReal : (negativeDepthDenominator n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [hMAux6]; push_cast; ring
  have hW : negativeWindowLength n (Module.finrank ℚ K) h = 2 * Lt * (pigeonholeBound n k κ + 2) := by
    rw [hKappa4, hkDef2, hDeltaDef, hDZeroDef, hHcDef, hRelDef, hLtDef]
    simp only [negativeWindowLength]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have hCongr3 := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) hqLower
  have hQBound13 : q + 1 ≤ N₀ / (2 * L) + 1 + pigeonholeBound n k κ := hTwoLe7
  have hHalfBound := Nat.mul_le_mul_left (2 * L) hQBound13
  have hCubeLe := Nat.mul_le_mul_right (pigeonholeBound n k κ + 1) hLBound3
  have hLtLower : 1 ≤ Lt := le_trans hLBound hLBound3
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact window_index_lower_bound hdm hCongr3 hm1
  · rw [hW]
    exact window_index_upper_bound hdm hHalfBound hCubeLe hLtLower hρ (Nat.lt_succ_iff.1 hε)
  · have hPrimeBound : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos hSqBound _
    have hb := mul_le_mul_of_nonneg_left hRpowBound
      (mul_nonneg hPrimeBound.le (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaNonneg).le)
    rw [hBezout2]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left hHAux3 hPrimeBound.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaNonneg)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) hDeltaNonneg)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / negativeDepthDenominator n (Module.finrank ℚ K) h := by
          rw [hMReal, pow_add, pow_mul]; ring

end ArithmeticCore.Roth2.Positivity2
