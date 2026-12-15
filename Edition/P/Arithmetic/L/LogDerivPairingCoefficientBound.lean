/- Reading edition
Bounds the coefficient norms of the logarithmic derivative pairing polynomials by a
combinatorial factor times the largest structure coefficient and a power of the dominant
coordinate, with a sharper nonarchimedean version.
-/

import P.Arithmetic.L.LogDerivativePairingStatements
import P.Arithmetic.C.CoefficientNormSubmultiplicativity
import P.Arithmetic.L.LogFormsCoefficientBound

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

namespace LogDerivPairingCoeffBound

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem coeff_sum_norm_add_le2 (p p' : MvPolynomial σ K) : coeffSumNorm v (p + p') ≤ coeffSumNorm v p + coeffSumNorm v p' := by
  classical
  have hsum : ∀ (r : MvPolynomial σ K) (S : Finset (σ →₀ ℕ)), r.support ⊆ S →
      coeffSumNorm v r = ∑ μ ∈ S, v (r.coeff μ) :=
    fun r S h => Finset.sum_subset h fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  rw [hsum _ _ support_add, hsum p _ Finset.subset_union_left, hsum p' _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

theorem coeff_sum_norm_sum_le {α : Type} (s : Finset α) (f : α → MvPolynomial σ K) :
    coeffSumNorm v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumNorm v (f i) :=
  Finset.le_sum_of_subadditive _ (by simp [coeffSumNorm]) (coeff_sum_norm_add_le2 v) _ _

theorem coeff_norm_C_mul_le (c : K) (p : MvPolynomial σ K) : coeffSumNorm v (C c * p) ≤ v c * coeffSumNorm v p := by
  have hsub : (C c * p).support ⊆ p.support := fun μ hμ =>
    mem_support_iff.mpr (right_ne_zero_of_mul (by simpa only [coeff_C_mul] using mem_support_iff.mp hμ))
  calc coeffSumNorm v (C c * p) ≤ ∑ μ ∈ p.support, v ((C c * p).coeff μ) := by
        unfold coeffSumNorm
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = v c * coeffSumNorm v p := by simp only [coeff_C_mul, map_mul, coeffSumNorm, Finset.mul_sum]

theorem coeff_sum_norm_C_le (c : K) : coeffSumNorm v (C c : MvPolynomial σ K) ≤ v c := by
  have hBase4 : coeffSumNorm v (1 : MvPolynomial σ K) ≤ 1 := by
    simpa using (coeff_norm_prod_submult K v σ ℕ ∅ fun _ => 1).1
  calc coeffSumNorm v (C c : MvPolynomial σ K) = coeffSumNorm v (C c * 1) := by rw [mul_one]
    _ ≤ v c * coeffSumNorm v (1 : MvPolynomial σ K) := coeff_norm_C_mul_le v c          1
    _ ≤ v c := mul_le_of_le_one_right (v.nonneg c) hBase4

theorem coeff_sup_norm_C_le (c : K) : coeffSupNorm3 v (C c : MvPolynomial σ K) ≤ v c := by
  classical
  refine Real.iSup_le (fun μ => ?_) (v.nonneg c)
  rw [coeff_C]
  split_ifs <;> simp

theorem abs_coeff_le_sup_norm (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ coeffSupNorm3 v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

theorem coeff_sum_norm_pow_le (p : MvPolynomial σ K) (k : ℕ) : coeffSumNorm v (p ^ k) ≤ coeffSumNorm v p ^ k := by
  simpa using (coeff_norm_prod_submult K v σ ℕ (Finset.range k) fun _ => p).1

theorem coeff_sup_norm_pow_le (hWitness : IsNonarchimedean v) (p : MvPolynomial σ K) (k : ℕ) :
    coeffSupNorm3 v (p ^ k) ≤ coeffSupNorm3 v p ^ k := by
  simpa using (coeff_norm_prod_submult K v σ ℕ (Finset.range k) fun _ => p).2 hWitness

theorem card_support_le_of_exponents_le {τ : Type} [Fintype τ] (p : MvPolynomial (τ ⊕ τ) K) (d : ℕ)
    (h : ∀ μ ∈ p.support, ∀ x, μ x ≤ d) : p.support.card ≤ (d + 1) ^ (2 * Fintype.card τ) := by
  classical
  have hmaps : Set.MapsTo (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) (p.support : Set ((τ ⊕ τ) →₀ ℕ))
      ((Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)) : Set (τ ⊕ τ → ℕ)) := by
    intro μ hμ
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun x => Finset.mem_range.mpr (Nat.lt_succ_of_le (h μ (Finset.mem_coe.mp hμ) x))
  have hinj : Set.InjOn (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) p.support :=
    fun μ _ ν _ hμν => DFunLike.coe_injective hμν
  calc p.support.card ≤ (Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (d + 1) ^ (2 * Fintype.card τ) := by simp [Fintype.card_piFinset, Fintype.card_sum, two_mul]

open Classical in
theorem normalized_linear_form_norm_bounds {τ : Type} (Λ : Set τ) (z : τ → K) {q : ℕ} (y : Fin q → τ → K) (b l : τ)
    (hΛ : ∀ l ∈ Λ, z l ≠ 0) (hy : ∀ j, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) :
    coeffSumNorm v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        q * v (z b) ^ (if l ∈ Λ then 0 else 1) ∧
      coeffSupNorm3 v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        v (z b) ^ (if l ∈ Λ then 0 else 1) := by
  set u : K := if l ∈ Λ then (z l)⁻¹ else 1
  have hEvalEq6 : ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) =
      ∑ j, C (u * y j l) * X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]
    split_ifs <;> simp [C_mul, mul_assoc]
  have hcoeff : ∀ j, v (u * y j l) ≤ v (z b) ^ (if l ∈ Λ then 0 else 1) := fun j => by
    have hj := hy j
    simp only [u]
    split_ifs at hj ⊢ with hl
    · rw [map_mul, map_inv₀, pow_zero]
      exact (inv_mul_le_one₀ (v.pos (hΛ l hl))).mpr hj
    · rw [one_mul, pow_one]
      exact hj
  rw [hEvalEq6]
  refine ⟨(LogFormsCoeffBound.coeff_norm_linear_form_le v _).trans ?_, LogFormsCoeffBound.coeff_sup_norm_linear_form_le v _ (by positivity) hcoeff⟩
  calc ∑ j, v (u * y j l) ≤ ∑ _j : Fin q, v (z b) ^ (if l ∈ Λ then 0 else 1) := Finset.sum_le_sum fun j _ => hcoeff j
    _ = q * v (z b) ^ (if l ∈ Λ then 0 else 1) := by simp

end LogDerivPairingCoeffBound

open LogDerivPairingCoeffBound

theorem log_deriv_pairing_coeff_bound : LogDerivPairingCoeffBound := by
  intro F _ v n τ _ Λ s z q y b b' a hτ hm hW hz hΛ hy
  classical
  set P := s.σ (a, b')
  set S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
  set V := v (z b)
  let g : τ ⊕ τ → MvPolynomial (Fin q) F :=
    Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ => v.nonneg _
  have hV0 : 0 ≤ V := v.nonneg _
  have hSum : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coeffSumNorm v p := fun _ => Finset.sum_nonneg fun _ _ => v.nonneg _
  have hSupNonneg2 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ coeffSupNorm3 v p := fun _ => Real.iSup_nonneg fun _ => v.nonneg _
  have hSRel : ∀ μ ∈ P.support, v (P.coeff μ) ≤ S := fun μ hμ =>
    le_ciSup (f := fun p : Σ i, (s.σ i).support => v ((s.σ p.1).coeff p.2)) (Set.finite_range _).bddAbove
      ⟨(a, b'), ⟨μ, hμ⟩⟩
  have hExp : tangentFormPolynomial s z y b' a = ∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x := by
    rw [tangentFormPolynomial, aeval_def, eval₂_eq', algebraMap_eq]
  have hdeg : ∀ μ ∈ P.support, ∑ l, μ (Sum.inl l) + ∑ l, (if l ∈ Λ then 0 else 1) * μ (Sum.inr l) = s.W ∧
      ∑ l, μ (Sum.inr l) = s.m := by
    intro μ hμ
    have h := s.homogeneous (a, b') (mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hmono : ∀ μ ∈ P.support, coeffSumNorm v (∏ x, g x ^ μ x) ≤ (q : ℝ) ^ s.m * V ^ s.W ∧
      (IsNonarchimedean v → coeffSupNorm3 v (∏ x, g x ^ μ x) ≤ V ^ s.W) := by
    intro μ hμ
    obtain ⟨hW', hm'⟩ := hdeg μ hμ
    have htan := fun l => normalized_linear_form_norm_bounds v Λ z y b l hΛ fun j => hy j l
    have hPowBound8 : ∀ k : τ → ℕ, (∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        (q : ℝ) ^ (∑ l, k l) * V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have hPowBound3 : ∀ k : τ → ℕ, (∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    refine ⟨?_, fun hWitness => ?_⟩
    · calc coeffSumNorm v (∏ x, g x ^ μ x) ≤ ∏ x, coeffSumNorm v (g x ^ μ x) :=
            (coeff_norm_prod_submult F v (Fin q) (τ ⊕ τ) Finset.univ _).1
        _ ≤ ∏ x, coeffSumNorm v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => hSum _) fun x _ => coeff_sum_norm_pow_le v _ _
        _ = (∏ l, coeffSumNorm v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, coeffSumNorm v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hSum _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hSum _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hSum _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (hSum _) ((coeff_sum_norm_C_le v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (hSum _) (htan l).1 _
        _ = (q : ℝ) ^ s.m * V ^ s.W := by
            rw [hPowBound8, Finset.prod_pow_eq_pow_sum, hm', ← hW', pow_add]
            ring
    · calc coeffSupNorm3 v (∏ x, g x ^ μ x) ≤ ∏ x, coeffSupNorm3 v (g x ^ μ x) :=
            (coeff_norm_prod_submult F v (Fin q) (τ ⊕ τ) Finset.univ _).2 hWitness
        _ ≤ ∏ x, coeffSupNorm3 v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => hSupNonneg2 _) fun x _ => coeff_sup_norm_pow_le v hWitness _ _
        _ = (∏ l, coeffSupNorm3 v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, coeffSupNorm3 v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hSupNonneg2 _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hSupNonneg2 _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hSupNonneg2 _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (hSupNonneg2 _) ((coeff_sup_norm_C_le v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (hSupNonneg2 _) (htan l).2 _
        _ = V ^ s.W := by
            rw [hPowBound3, Finset.prod_pow_eq_pow_sum, ← hW', pow_add]
  have hbound : ∀ μ ∈ P.support, ∀ x, μ x ≤ 2 * n := by
    intro μ hμ x
    obtain ⟨hW', hm'⟩ := hdeg μ hμ
    cases x with
    | inl l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inl l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    | inr l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
  have hcard : (P.support.card : ℝ) ≤ (2 * n + 1) ^ (2 * n) := by
    have h := card_support_le_of_exponents_le P (2 * n) hbound
    have h' : (2 * n + 1) ^ (2 * Fintype.card τ) ≤ (2 * n + 1) ^ (2 * n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h.trans h'
  rw [hExp]
  refine ⟨?_, fun hWitness => ?_⟩
  · calc coeffSumNorm v (∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x)
        ≤ ∑ μ ∈ P.support, coeffSumNorm v (C (P.coeff μ) * ∏ x, g x ^ μ x) := coeff_sum_norm_sum_le v _ _
      _ ≤ ∑ _μ ∈ P.support, S * ((q : ℝ) ^ s.m * V ^ s.W) := Finset.sum_le_sum fun μ hμ =>
          (coeff_norm_C_mul_le v _ _).trans (mul_le_mul (hSRel μ hμ) (hmono μ hμ).1 (hSum _) hS0)
      _ = P.support.card * (S * ((q : ℝ) ^ s.m * V ^ s.W)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * n + 1) ^ (2 * n) * (S * ((q : ℝ) ^ s.m * V ^ s.W)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * n + 1) ^ (2 * n) * q ^ s.m * S * V ^ s.W := by ring
  · have hB : 0 ≤ S * V ^ s.W := by positivity
    refine Real.iSup_le (fun ν => ?_) hB
    rw [coeff_sum]
    simp only [coeff_C_mul]
    refine Finset.sum_induction _ (fun x => v x ≤ S * V ^ s.W) (fun x x' hx hx' => (hWitness x x').trans (max_le hx hx'))
      (by rw [map_zero]; exact hB) fun μ hμ => ?_
    rw [map_mul]
    exact mul_le_mul (hSRel μ hμ) ((abs_coeff_le_sup_norm v _ _).trans ((hmono μ hμ).2 hWitness)) (v.nonneg _) hS0

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
