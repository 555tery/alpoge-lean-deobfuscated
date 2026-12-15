/- Reading edition
Constructs intermediate products replacing binary forms by monomials, bounds their
degrees, and uses consecutive polynomial identities to establish product null space
closure.
-/

import P.ExplicitBounds.W.WittWeightAndNullChainInduction
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2.ProductNullSpace
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem total_degree_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem binomial_term_total_degree_le (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem bilinear_sum_total_degree_le (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem exists_binary_form_decomposition (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := WeightBounds.X_pow_mul_mem_ideal_sup h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have hRenameEqAeval : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hRenamedEq := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hRenameEqAeval] at hRenamedEq
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * hRenamedEq
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := bilinear_sum_total_degree_le s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine total_degree_sum_le _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have hConstPowDegree := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at hConstPowDegree
    have hMulILe := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_total_degree_le s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine total_degree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomial_term_total_degree_le s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem partial_sum_le_level_exponent (d integerShift : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * integerShift + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ levelExponent2 d integerShift G (n + 1) := by
  induction n with
  | zero => simp [levelExponent2]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ levelExponent2 d integerShift G (n + 1) + integerShift + (d - 1) * G (n + 2)
    omega

theorem level_exponent_succ_mono (d integerShift : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    levelExponent2 d integerShift G (a + 1) ≤ levelExponent2 d integerShift G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ levelExponent2 d integerShift G (b + 1) + integerShift + (d - 1) * G (b + 2)
    omega

theorem factor_degree_sum_le_level_exponent (d integerShift : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (integerShift + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ levelExponent2 d integerShift G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact partial_sum_le_level_exponent d integerShift G n

section forms2
variable {K : Type} [Field K] {d : ℕ}

def binaryFormFactor (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def replacementMonomial (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def partialReplacementFactor (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then binaryFormFactor h i else replacementMonomial δ G i

def partialReplacementProduct (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, partialReplacementFactor h δ G n i

theorem binary_form_factor_total_degree_le (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (binaryFormFactor h i).totalDegree ≤ δ i := by
  have H : (binaryFormFactor h i).IsHomogeneous (1 * δ i) := by
    unfold binaryFormFactor
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem total_degree_prod_x_le_card {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem replacement_monomial_total_degree_le (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (replacementMonomial (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold replacementMonomial
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := total_degree_prod_x_le_card (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem interpolated_factor_total_degree_le {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {integerShift : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ integerShift) (n : ℕ) (i : Fin d) :
    (partialReplacementFactor h δ G n i).totalDegree ≤ integerShift + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold partialReplacementFactor
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (binary_form_factor_total_degree_le h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (replacement_monomial_total_degree_le δ G i).trans (by have := hδ i; omega)

theorem interpolated_product_total_degree_le {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {integerShift
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ integerShift) {n : ℕ} (hn : n ≤ d) :
    (partialReplacementProduct h δ G n).totalDegree ≤ levelExponent2 d integerShift G (n + 1) := by
  unfold partialReplacementProduct
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => interpolated_factor_total_degree_le G hh hδ n i)).trans (factor_degree_sum_le_level_exponent
        d integerShift G hn)

theorem interpolated_product_step_factorization (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    partialReplacementProduct h δ G j = binaryFormFactor h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, partialReplacementFactor h δ G j i ∧
    partialReplacementProduct h δ G (j + 1) = replacementMonomial δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, partialReplacementFactor h δ G j i := by
  constructor
  · rw [partialReplacementProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [partialReplacementFactor]
  · rw [partialReplacementProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [partialReplacementFactor]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hCastINeJ : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [partialReplacementFactor]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def pairVariableMap (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def renamedInterpolatedProduct (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (pairVariableMap a cc) (partialReplacementProduct h δ G n)

theorem rename_binary_form_factor (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (pairVariableMap a cc) (binaryFormFactor h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (pairVariableMap a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [pairVariableMap]
  exact DFunLike.congr_fun this (h i)

theorem rename_replacement_monomial (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (pairVariableMap a cc) (replacementMonomial (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [replacementMonomial, pairVariableMap, map_prod]

theorem renamed_interpolated_product_zero (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    renamedInterpolatedProduct a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold renamedInterpolatedProduct partialReplacementProduct
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [partialReplacementFactor, if_pos (Nat.zero_le _), rename_binary_form_factor]

theorem renamed_final_product_is_monomial (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, renamedInterpolatedProduct a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have hPOne : P 1 := ⟨0, by simp⟩
  have hPPow : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hPProd : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul hPOne fun i _ => hX i
  show P (renamedInterpolatedProduct a cc h δ G d)
  unfold renamedInterpolatedProduct partialReplacementProduct
  rw [map_prod]
  refine Finset.prod_induction _ P hmul hPOne fun i _ => ?_
  rw [partialReplacementFactor, if_neg (not_le.2 i.isLt), rename_replacement_monomial]
  exact hmul _ _ (hPPow _ _ (hX i)) (hPPow _ _ (hPProd _))

theorem exists_interpolation_step_identity (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {integerShift : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift) {j : ℕ} (hj : j < d) :
    ∃ A B hBMem4 : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ levelExponent2 d integerShift G (j + 1) + (G (j + 2) + integerShift) ∧
      hBMem4.totalDegree ≤ levelExponent2 d integerShift G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + integerShift) ∧
      C (M ^ G (j + 2)) * renamedInterpolatedProduct a cc h δ G (j + 1) = renamedInterpolatedProduct a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * hBMem4 := by
  obtain ⟨hF, hProdMemSpan⟩ := interpolated_product_step_factorization h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with hiBound3
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := exists_binary_form_decomposition (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, partialReplacementFactor h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have hXPowMulEqProdPow : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (pairVariableMap a cc) (replacementMonomial (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    rename_replacement_monomial a cc δ G i0
  have hRecursion2 : C (M ^ G (j + 2)) * renamedInterpolatedProduct a cc h δ G (j + 1) =
      renamedInterpolatedProduct a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (pairVariableMap a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (pairVariableMap a cc) R * C'
          * Q₃) := by
    unfold renamedInterpolatedProduct
    rw [hProdMemSpan, hF, map_mul, map_mul, hM, rename_binary_form_factor]
    linear_combination (rename (pairVariableMap a cc) R * C') * hE + (rename (pairVariableMap a cc) R *
        Q₂) * hXPowMulEqProdPow
  have hRDegreeBound : R.totalDegree ≤ levelExponent2 d integerShift G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      interpolated_factor_total_degree_le G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (factor_degree_sum_le_level_exponent d integerShift G
          hj.le)
  have hRenamedRDegreeBound := (totalDegree_rename_le (pairVariableMap a cc) R).trans hRDegreeBound
  have hCDegreeBound : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := total_degree_prod_x_le_card (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (pairVariableMap a cc) R * Q₂, rename (pairVariableMap a cc) R * C' * Q₃, ?_,
      ?_, ?_, hRecursion2⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (pairVariableMap a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (pairVariableMap a cc) R) C'
    omega

end forms2

theorem exists_monomial_in_product_null_space {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k halfK integerShift kY : ℕ} {r : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ι × Fin d => m + 1)}
    {seqIndex : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : CoordPolynomial K fun _ : ι × Fin d => m + 1} {yWeight : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → seqIndex j = cc ∧ g j = G (j + 1) ∧
      yWeight + max (τ a) (τ cc) * levelExponent2 d integerShift G (j + 1) ≤ γ j)
    (hkYBound : kY + 4 * (levelExponent2 d integerShift G (d + 1) + G (d + 1) + integerShift + 2) ≤ halfK) (hk : 2 * halfK ≤ k)
    (hrel : ∀ i, wittFrobeniusSubstitution p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ relationSpace p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift)
    (hYMem10 : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hYWeight2 : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) yWeight)
    (hProdMemSpan : Y * wittFrobeniusSubstitution p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (productNullSpace p K d m k r seqIndex τ γ g 1 ⊔ relationSpace p K (m + 1) k r) * weightAtMost p (fun _ : ι × Fin d => m +
          1) K 1 halfK) :
    ∃ e : Fin d → ℕ, Y * wittFrobeniusSubstitution p _ K (∏ i, X (cc, i) ^ e i) ∈ productNullSpace p K d m k r seqIndex τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := renamed_final_product_is_monomial (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have hMaxTauNonneg : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have hRenamedTauLeMax : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (pairVariableMap a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [pairVariableMap]
    · first | exact le_max_right _ _ | simp [pairVariableMap]
  have hFrobeniusWeight : ∀ n, 1 ≤ n → n ≤ d →
      Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G n) ∈ weightAtMost p (fun _ : ι × Fin d =>
          m + 1) K 1 (k : ℝ) ∧
      Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G n) ∈ weightAtMost p (fun _ : ι × Fin d =>
          m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := interpolated_product_total_degree_le G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := level_exponent_succ_mono d integerShift G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := frobenius_weight_le_of_degree_le (p := p) (m := m) (renamedInterpolatedProduct a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine mem_weight_at_most_of_le3 (mul_mem_weightAtMost hYMem10 hb) ?_
      exact_mod_cast (show kY + levelExponent2 d integerShift G (d + 1) ≤ k by omega)
    · have hb := frobenius_rename_mem_weight_at_most (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) hMaxTauNonneg (pairVariableMap a cc) hRenamedTauLeMax (partialReplacementProduct h δ G n)
      refine mem_weight_at_most_of_le3 (mul_mem_weightAtMost hYWeight2 hb) (le_trans ?_ hγ)
      have hc : ((partialReplacementProduct h δ G n).totalDegree : ℝ) ≤ levelExponent2 d integerShift G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc hMaxTauNonneg]
  refine mem_null_of_iterated_steps (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (seqIndex j, i))) ^ g j)
    (halfK := halfK) (fun n => Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G n)) hd hk ?_ ?_ hFrobeniusWeight
  · show Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G 0) ∈ _
    rw [renamed_interpolated_product_zero]
    exact hProdMemSpan
  · intro j hj _
    obtain ⟨hWeightAtSucc, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, hBMem4, dA, hBDegree, hBlockAux, hRecursion2⟩ := exists_interpolation_step_identity a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ levelExponent2 d integerShift G (j + 2) := by
      show _ ≤ levelExponent2 d integerShift G (j + 1) + integerShift + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ levelExponent2 d integerShift G (d + 1) :=
      hA1.trans (level_exponent_succ_mono d integerShift G (show j + 1 ≤ d by omega))
    have hDegreeBoundMono : levelExponent2 d integerShift G (j + 1) ≤ levelExponent2 d integerShift G (d + 1) :=
        level_exponent_succ_mono d integerShift G hj.le
    have hG : G (j + 2) ≤ levelExponent2 d integerShift G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ halfK →
        wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K f ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (halfK : ℝ) :=
      fun f N hf hN => frobenius_weight_le_of_degree_le f (hf.trans hN)
    have hDegreeToWeight : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ halfK →
        Y * wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K f ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (halfK :
            ℝ) :=
      fun f N hf hN => mem_weight_at_most_of_le3 (mul_mem_weightAtMost hYMem10 (frobenius_weight_le_of_degree_le f hf))
          (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (seqIndex (j + 1), i))) ^ g (j +
            1)} ⊔ relationSpace p K (m + 1) k r ⊔
        Submodule.span K {Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G j)}) *
            weightAtMost p (fun _ : ι × Fin d => m
            + 1) K 1 (halfK : ℝ)
    rw [hWeightAtSucc, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have hFrobeniusCompatibility := congrArg (wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K) hRecursion2
    simp only [map_add, map_mul, map_pow, map_prod, frobenius_lift_constant_eq_algebra_map] at hFrobeniusCompatibility
    have key : (M₀ ^ G (j + 2)) • (Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G (j + 1))) =
        Y * wittFrobeniusSubstitution p _ K (renamedInterpolatedProduct a cc h δ G j) * wittFrobeniusSubstitution p _ K A +
        (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y *
            wittFrobeniusSubstitution p _ K B) +
        wittFrobeniusSubstitution p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * wittFrobeniusSubstitution p _ K hBMem4) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * hFrobeniusCompatibility
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (hDegreeToWeight B _ hBDegree (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (hDegreeToWeight hBMem4 _ hBlockAux (by omega))

end ArithBounds.SubspaceTheorem2.ProductNullSpace

namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory

theorem product_null_space_closure : ProductNullSpaceClosure := by
  intro p _ ι κ _ _ _ d m k halfK integerShift kY r seqIndex τ γ g G a cc s₀ t₀ M₀ Y yWeight h δ hd _ hM hτ hst hkYBound hk
      hrel hh hYMem10 hYWeight2 hProdMemSpan
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hM' : ((M₀ : ℤ) : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (PrimeCoordinates.PrimeFieldClosure p) p M₀).1 e)
  exact ProductNullSpace.exists_monomial_in_product_null_space hd hM' hτ hst hkYBound hk hrel hh hYMem10 hYWeight2 hProdMemSpan

end ArithBounds.SubspaceTheorem2
