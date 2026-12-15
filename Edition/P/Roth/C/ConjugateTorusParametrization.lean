/- Reading edition
Proves height, torus-monomial and Liouville-type lemmas, then rewrites a real exponential
polynomial with conjugate data as twice a real part of torus monomials in a parameter
approximable along powers.
-/

import P.Roth.L.LinearRecurrencePositivityDefs
import P.Roth.N.NegativeValueInBoundedWindow

noncomputable section

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 NumberField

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
  have hScaledEq2 : formHeight2 ![w - 1] = scalarHeight (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (exp_nat_le_three_pow _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight2 ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [hScaledEq2]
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


private theorem exists_torus_param_conj_ratios {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (hBeta : ∀ s, β s ≠ 0) (hBetaScaleLeH : ∀ s, scalarHeight (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ torsionBound2 (Module.finrank ℚ K) ∧ IsOnUnitTorus y ∧
      (∀ s j, |E s j| ≤ (factorialPowBound n (boxSizeBound n (Module.finrank ℚ K)
        (2 * h * torsionBound2 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = monomialEval y (E s)) ∧
      ∀ z : Fin n → ℂ, IsOnUnitTorus z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - monomialEval z (E s)‖ < 1 / (k : ℝ) := by
  have hTorsionCard : TorsionOrderBoundSpec := exists_bounded_torsion_exponent
  have hHeightEstimates : MultiplicativeRelationBasisSpec :=
    small_torsion_relations_generate small_height_root_of_unity twice_degree_height_eq_abs_log_sum scalar_height_basic_facts
  have hCoreAux2 : BoundedTorusParametrization := exists_torus_multiplicative_param
  have hKW2 : QuantitativeTorusApproximation := quantitative_torus_approximation
  have hHC : BasicScalarHeightBounds := scalar_height_basic_facts
  classical
  obtain ⟨L, hLBound, hLBound3, hTorsion7⟩ := hTorsionCard K
  set Lt := torsionBound2 (Module.finrank ℚ K) with hLtDef
  set hRel11 := 2 * h * Lt with hRelDef
  have hTauBeta : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (hBeta s)
  have hSigmaBeta2 : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (hBeta s)
  have hRatioBound7 : ∀ x : K, scalarHeight (τ x) = scalarHeight x := (hHC K).2.2.2.2.1 τ
  have hPairNondeg : (L : ℝ) ≤ Lt := by exact_mod_cast hLBound3
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hBeta s) (inv_ne_zero (hTauBeta s))
  have hSignBound : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have hSigmaMu : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hNormMu : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [hSigmaMu, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hSigmaBeta2 s))]
  have hMuDivPos : ∀ s, scalarHeight (μ s) ≤ 2 * h := fun s => by
    have h1 := logHeight_mul_le3 (β s) (τ (β s))⁻¹
    rw [logHeight_inv, hRatioBound7] at h1
    have := hBetaScaleLeH s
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
  have hEBound17 : ∀ j i, |E j i| ≤
      (factorialPowBound n (boxSizeBound n (Module.finrank ℚ K) hRel11) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hBasisData _ _
    · simp
  refine ⟨L, E, y', hLBound, hLBound3, hyPrimeUnit, hEBound17, fun s => by rw [← hμs, ← hνs]; exact hSigmaNuEq s, ?_⟩
  intro z hz k hkReal
  have hRelation21 : ∀ c' : Fin n → ℤ, monomialEval (fun j => σ (ν j)) c' = 1 →
      monomialEval (fun j => monomialEval z (E j)) c' = 1 := by
    intro c' hc'
    have hres : IsOnUnitTorus (fun i : Fin hyPolar => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := hExpand3 _ hres c' hc'
    simpa only [hEvalAux14] using h1
  have hFieldBound5 := hHC K
  set κ := 3 ^ (Module.finrank ℚ K * (n * gridScale2 n k * hRel11 + 1)) with hKappa4
  have hGap : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ gridScale2 n k) →
      monomialEval (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖monomialEval (fun j => σ (ν j)) c' - 1‖ := by
    intro c' hCoeffNorm hNonzero
    rw [hmono] at hNonzero ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => hNonzero (by rw [h1, map_one])
    have hhNonneg2 : ∀ x : K, 0 ≤ scalarHeight x := hFieldBound5.2.2.1
    have hHtBound : scalarHeight (∏ j, ν j ^ c' j) ≤ ((n * gridScale2 n k * hRel11 : ℕ) : ℝ) := by
      refine (hFieldBound5.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have hKappaPos : 0 < κ := by rw [hKappa4]; positivity
  have hzt : IsOnUnitTorus (fun j => monomialEval z (E j)) := fun j => norm_torusMonomial_eq_one hz _
  obtain ⟨q, -, -, hqz⟩ := hKW2 n (fun j => σ (ν j)) (fun j => monomialEval z (E j))
    hSigmaNu hzt hRelation21 k κ hkReal hKappaPos hGap 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem pow_split_by_period (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem exists_torus_form_of_expPoly {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (hBeta : ∀ i, β i ≠ 0) (hBetaScaleLeH : ∀ i, scalarHeight (β i) ≤ h)
    (hPSpec : ∀ i j, scalarHeight ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ torsionBound2 (Module.finrank ℚ K) ∧ IsOnUnitTorus y ∧
      (∀ i j, |E i j| ≤ (factorialPowBound n (boxSizeBound n (Module.finrank ℚ K)
          (2 * h * torsionBound2 (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, scalarHeight ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * torsionBound2 (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, IsOnUnitTorus z →
          (laurentPolyEval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), realDominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (dominantModulus2 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (laurentPolyEval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, IsOnUnitTorus z →
          0 ≤ (laurentPolyEval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ realDominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (IsStableClass2 (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, IsOnUnitTorus z →
          0 ≤ (laurentPolyEval (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have hHC : BasicScalarHeightBounds := scalar_height_basic_facts
  obtain ⟨L, E, y, hLBound, hLBound3, hy, hEBound17, hSigmaNuEq, hDense2⟩ :=
    exists_torus_param_conj_ratios σ τ hτ n h β hBeta hBetaScaleLeH
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at hSigmaNuEq hDense2
  have hSigmaBeta2 : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (hBeta s)
  have hRatioBound7 : ∀ x : K, scalarHeight (τ x) = scalarHeight x := (hHC K).2.2.2.2.1 τ
  have hhNonneg2 : ∀ x : K, 0 ≤ scalarHeight x := (hHC K).2.2.1
  have hSigmaMu : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = dominantModulus2 (fun i => σ (β i)) →
      σ (β s) ^ 2 = (dominantModulus2 (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (hSigmaBeta2 s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (dominantModulus2 (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [hSigmaMu, ← hm]
    field_simp
  have hMuDivPos : ∀ s, scalarHeight (μ s) ≤ 2 * h := fun s => by
    have h1 := logHeight_mul_le3 (β s) (τ (β s))⁻¹
    rw [logHeight_inv, hRatioBound7] at h1
    have := hBetaScaleLeH s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = dominantModulus2 (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨hIdem4, hee⟩ : ∃ hIdem4 : Fin (2 * n) → Fin n → ℤ, hIdem4 = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have hNondeg : ∀ r ε (x : ℝ) (z : Fin n → ℂ), IsOnUnitTorus z →
      laurentPolyEval (fun i => (cc r ε i).eval₂ σ (x : ℂ)) hIdem4 z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * monomialEval z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← sum_add_conj_eq_two_re _ E hz, laurentPolyEval, sum_fin_two_mul_split]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have hHAux4 : ∀ r ε q (x : ℝ), ∑ i ∈ maximalModulusIndices (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((dominantModulus2 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [maximalModulusIndices, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = dominantModulus2 (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [pow_split_by_period _ _ _ _ (hsq s hs)]
    · simp [hs]
  have hMappedEval : ∀ r ε q (x : ℝ), realDominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus2 (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [realDominantPart]
    rw [hHAux4 r ε q x]
    have h1 : ((dominantModulus2 (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((dominantModulus2 (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have hScaledEq2 : ∀ r ε q (x : ℝ), realDominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus2 (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (laurentPolyEval (fun i => (cc r ε i).eval₂ σ (x : ℂ)) hIdem4 (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [hMappedEval, hNondeg r ε x _ (onTorus_pow hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, monomialEval (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [torusMonomial_pow_coords, hSigmaNuEq]
    simp only [h2]
    ring
  have hcHAux : ∀ r ε, r < L → ε < 2 → ∀ s j, scalarHeight ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * torsionBound2 (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have hRankAux : (r : ℝ) ≤ torsionBound2 (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans hLBound3
    have hLeOne : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have hNotMaxIdeal : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := logHeight_mul_le3 ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := logHeight_mul_le3 (β s ^ ε) (μ s ^ r)
      rw [logHeight_pow3, logHeight_pow3] at h2
      have h3 := hMuDivPos s
      have h4 := hPSpec s j
      have h5 := hBetaScaleLeH s
      have h6 := hhNonneg2 (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right hLeOne h6,
        mul_le_mul_of_nonneg_right hRankAux (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, logHeight_zero2]; positivity
  have hcDegree2 : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, hIdem4, y, hLBound, hLBound3, hy, ?_, ?_, ?_, ?_, hScaledEq2, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact hEBound17 _ _
    · rw [Pi.neg_apply, abs_neg]; exact hEBound17 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact hcHAux r ε hr hε _ j
    · rw [coeff_map, hRatioBound7]; exact hcHAux r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact hcDegree2 r ε _
    · exact natDegree_map_le.trans (hcDegree2 r ε _)
  · intro r ε x z hz
    rw [hNondeg r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [hScaledEq2]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (onTorus_pow hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [hNondeg r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, hGEq2⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * monomialEval z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [hGEq2]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have hMBound : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have hkPos : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg hMBound (by linarith)) hk
    obtain ⟨q, hq⟩ := hDense2 z hz k (by exact_mod_cast hkPos)
    have hApprox2 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * monomialEval z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have hRealSum : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * monomialEval z (E s)).re = G := by
      rw [hGEq2, Complex.re_sum]
    have hTailBound := (Complex.re_le_norm _).trans hApprox2
    rw [Complex.sub_re, hRealSum] at hTailBound
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ hkPos]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [hMappedEval] at hV
    rcases eq_or_ne (dominantModulus2 (fun i => σ (β i))) 0 with hRBound | hRBound
    · have hGNonneg : G = 0 := by
        rw [hGEq2]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = dominantModulus2 (fun i => σ (β i)) := by
          rw [hRBound]; exact norm_ne_zero_iff.2 (hSigmaBeta2 s)
        simp [hc, hs]
      linarith
    · have hSqBound : 0 < dominantModulus2 (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hRBound))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos hSqBound _) hS))

end ArithmeticCore.Roth2.Positivity2
