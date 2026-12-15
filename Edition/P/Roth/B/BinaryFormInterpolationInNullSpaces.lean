/- Reading edition
Replaces homogeneous binary factors successively by monomials with controlled degrees and
uses the resulting identities to establish product null space closure.
-/

module
public import P.Roth.W.WittFrobeniusWeightsAndNullChains
public import P.CoordinateModels.B.BinaryHomogeneousIdealMembership

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2.ProductNullSpace
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem totalDegree_sum_le_of_forall_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem totalDegree_binomialTerm_le (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k : MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem totalDegree_sum_two_products_le_two (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem exists_binary_form_power_decomposition (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (G - k))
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
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂ k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hRenamedEq := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hRenameEqAeval] at hRenamedEq
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * hRenamedEq
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := totalDegree_sum_two_products_le_two s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine totalDegree_sum_le_of_forall_le _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have hConstPowDegree := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at hConstPowDegree
    have hMulILe := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine totalDegree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (totalDegree_binomialTerm_le s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine totalDegree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (totalDegree_binomialTerm_le s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem degree_sum_le_levelExponent (d integerShift : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * integerShift + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ accumulatedLevelDegree d integerShift G (n + 1) := by
  induction n with
  | zero => simp [accumulatedLevelDegree]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ accumulatedLevelDegree d integerShift G (n + 1) + integerShift + (d - 1) * G (n + 2)
    omega

theorem levelExponent_succ_mono (d integerShift : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    accumulatedLevelDegree d integerShift G (a + 1) ≤ accumulatedLevelDegree d integerShift G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ accumulatedLevelDegree d integerShift G (b + 1) + integerShift + (d - 1) * G (b + 2)
    omega

theorem sum_stageFactor_bounds_le_levelExponent (d integerShift : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (integerShift + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ accumulatedLevelDegree d integerShift G (n + 1) := by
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
  exact degree_sum_le_levelExponent d integerShift G n

section forms2
variable {K : Type} [Field K] {d : ℕ}

def binaryFormAt (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def replacementMonomial (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def stageFactor2 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then binaryFormAt h i else replacementMonomial δ G i

def stageProduct (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, stageFactor2 h δ G n i

theorem totalDegree_binaryFormAt_le (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (binaryFormAt h i).totalDegree ≤ δ i := by
  have H : (binaryFormAt h i).IsHomogeneous (1 * δ i) := by
    unfold binaryFormAt
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem totalDegree_prod_X_le_card2 {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem totalDegree_replacementMonomial_le (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (replacementMonomial (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold replacementMonomial
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := totalDegree_prod_X_le_card2 (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 : Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem totalDegree_stageFactor_le {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {integerShift : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ integerShift) (n : ℕ) (i : Fin d) :
    (stageFactor2 h δ G n i).totalDegree ≤ integerShift + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0 := by
  unfold stageFactor2
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (totalDegree_binaryFormAt_le h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (totalDegree_replacementMonomial_le δ G i).trans (by have := hδ i; omega)

theorem totalDegree_stageProduct_le_levelExponent {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {integerShift : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ integerShift) {n : ℕ} (hn : n ≤ d) :
    (stageProduct h δ G n).totalDegree ≤ accumulatedLevelDegree d integerShift G (n + 1) := by
  unfold stageProduct
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => totalDegree_stageFactor_le G hh hδ n i)).trans (sum_stageFactor_bounds_le_levelExponent d integerShift G hn)

theorem stageProduct_succ_factorization (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j : ℕ} (hj : j < d) :
    stageProduct h δ G j = binaryFormAt h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, stageFactor2 h δ G j i ∧
    stageProduct h δ G (j + 1) = replacementMonomial δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, stageFactor2 h δ G j i := by
  constructor
  · rw [stageProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [stageFactor2]
  · rw [stageProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [stageFactor2]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hCastINeJ : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [stageFactor2]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def binaryVariableMap (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def renamedStageProduct (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (binaryVariableMap a cc) (stageProduct h δ G n)

theorem rename_binaryFormAt (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (binaryVariableMap a cc) (binaryFormAt h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (binaryVariableMap a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [binaryVariableMap]
  exact DFunLike.congr_fun this (h i)

theorem rename_replacementMonomial (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (binaryVariableMap a cc) (replacementMonomial (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [replacementMonomial, binaryVariableMap, map_prod]

theorem renamedStageProduct_zero (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    renamedStageProduct a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold renamedStageProduct stageProduct
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [stageFactor2, if_pos (Nat.zero_le _), rename_binaryFormAt]

theorem exists_renamedStageProduct_eq_prod_X_pow (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, renamedStageProduct a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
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
  show P (renamedStageProduct a cc h δ G d)
  unfold renamedStageProduct stageProduct
  rw [map_prod]
  refine Finset.prod_induction _ P hmul hPOne fun i _ => ?_
  rw [stageFactor2, if_neg (not_le.2 i.isLt), rename_replacementMonomial]
  exact hmul _ _ (hPPow _ _ (hX i)) (hPPow _ _ (hPProd _))

theorem exists_stage_step_decomposition (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) (M : K)
    {integerShift : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift) {j : ℕ} (hj : j < d) :
    ∃ A B hBMem4 : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ accumulatedLevelDegree d integerShift G (j + 1) + (G (j + 2) + integerShift) ∧
      hBMem4.totalDegree ≤ accumulatedLevelDegree d integerShift G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + integerShift) ∧
      C (M ^ G (j + 2)) * renamedStageProduct a cc h δ G (j + 1) = renamedStageProduct a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * hBMem4 := by
  obtain ⟨hF, hOneLeF⟩ := stageProduct_succ_factorization h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with hiBound3
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := exists_binary_form_power_decomposition (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, stageFactor2 h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j + 2) with hC'
  have hProdPow : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (binaryVariableMap a cc) (replacementMonomial (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    rename_replacementMonomial a cc δ G i0
  have hRecursion2 : C (M ^ G (j + 2)) * renamedStageProduct a cc h δ G (j + 1) = renamedStageProduct a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (binaryVariableMap a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (binaryVariableMap a cc) R * C' * Q₃) := by
    unfold renamedStageProduct
    rw [hOneLeF, hF, map_mul, map_mul, hM, rename_binaryFormAt]
    linear_combination (rename (binaryVariableMap a cc) R * C') * hE + (rename (binaryVariableMap a cc) R * Q₂) * hProdPow
  have hRDegreeBound : R.totalDegree ≤ accumulatedLevelDegree d integerShift G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      totalDegree_stageFactor_le G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (sum_stageFactor_bounds_le_levelExponent d integerShift G hj.le)
  have hRenamedRDegreeBound := (totalDegree_rename_le (binaryVariableMap a cc) R).trans hRDegreeBound
  have hCDegreeBound : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := totalDegree_prod_X_le_card2 (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (binaryVariableMap a cc) R * Q₂, rename (binaryVariableMap a cc) R * C' * Q₃, ?_, ?_, ?_, hRecursion2⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (binaryVariableMap a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (binaryVariableMap a cc) R) C'
    omega

end forms2

theorem exists_mul_frobeniusLift_mem_productNullSpace {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {d m k levelStepCount integerShift kY : ℕ} {r : CoordinateFamily p (κ × Fin d) (CoordPolynomial K fun _ : ι × Fin d => m + 1)}
    {sum_product_of_injective_placement : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : CoordPolynomial K fun _ : ι × Fin d => m + 1} {epsilon2 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → sum_product_of_injective_placement j = cc ∧ g j = G (j + 1) ∧
      epsilon2 + max (τ a) (τ cc) * accumulatedLevelDegree d integerShift G (j + 1) ≤ γ j)
    (hKLe : kY + 4 * (accumulatedLevelDegree d integerShift G (d + 1) + G (d + 1) + integerShift + 2) ≤ levelStepCount) (hk : 2 * levelStepCount ≤ k)
    (hrel : ∀ i, wittFrobeniusSubstitution p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ relationSpace p K (m + 1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ integerShift)
    (hYMem10 : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hMapY : Y ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) epsilon2)
    (hOneLeF : Y * wittFrobeniusSubstitution p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (frobeniusProductNull p K d m k r sum_product_of_injective_placement τ γ g 1 ⊔ relationSpace p K (m + 1) k r) * weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 levelStepCount) :
    ∃ e : Fin d → ℕ, Y * wittFrobeniusSubstitution p _ K (∏ i, X (cc, i) ^ e i) ∈ frobeniusProductNull p K d m k r sum_product_of_injective_placement τ γ g (d + 1) := by
  obtain ⟨e, he⟩ := exists_renamedStageProduct_eq_prod_X_pow (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have hMaxTauNonneg : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have hTauLeMax : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (binaryVariableMap a cc v) ≤ max (τ a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [binaryVariableMap]
    · first | exact le_max_right _ _ | simp [binaryVariableMap]
  have hFrobeniusWeight : ∀ n, 1 ≤ n → n ≤ d →
      Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G n) ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G n) ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) (γ n) := by
    intro n h1 hn
    have hdn := totalDegree_stageProduct_le_levelExponent G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := levelExponent_succ_mono d integerShift G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := frobeniusLift_mem_weight_one_of_degree_le (p := p) (m := m) (renamedStageProduct a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine mem_weightAtMost_of_le (mul_mem_weightAtMost hYMem10 hb) ?_
      exact_mod_cast (show kY + accumulatedLevelDegree d integerShift G (d + 1) ≤ k by omega)
    · have hb := frobeniusLift_rename_mem_weightAtMost (p := p) (m := m) (ω := fun x : ι × Fin d => τ x.1) hMaxTauNonneg (binaryVariableMap a cc) hTauLeMax (stageProduct h δ G n)
      refine mem_weightAtMost_of_le (mul_mem_weightAtMost hMapY hb) (le_trans ?_ hγ)
      have hc : ((stageProduct h δ G n).totalDegree : ℝ) ≤ accumulatedLevelDegree d integerShift G (n + 1) := by exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc hMaxTauNonneg]
  refine mem_null_succ_of_stage_induction (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (sum_product_of_injective_placement j, i))) ^ g j)
    (levelStepCount := levelStepCount) (fun n => Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G n)) hd hk ?_ ?_ hFrobeniusWeight
  · show Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G 0) ∈ _
    rw [renamedStageProduct_zero]
    exact hOneLeF
  · intro j hj _
    obtain ⟨hWeightAtSucc, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, hBMem4, dA, hBDegree, hBlockAux, hRecursion2⟩ := exists_stage_step_decomposition a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ accumulatedLevelDegree d integerShift G (j + 2) := by
      show _ ≤ accumulatedLevelDegree d integerShift G (j + 1) + integerShift + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ accumulatedLevelDegree d integerShift G (d + 1) :=
      hA1.trans (levelExponent_succ_mono d integerShift G (show j + 1 ≤ d by omega))
    have hDegreeBoundMono : accumulatedLevelDegree d integerShift G (j + 1) ≤ accumulatedLevelDegree d integerShift G (d + 1) := levelExponent_succ_mono d integerShift G hj.le
    have hG : G (j + 2) ≤ accumulatedLevelDegree d integerShift G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ levelStepCount →
        wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K f ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (levelStepCount : ℝ) :=
      fun f N hf hN => frobeniusLift_mem_weight_one_of_degree_le f (hf.trans hN)
    have hDegreeToWeight : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ levelStepCount →
        Y * wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K f ∈ weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (levelStepCount : ℝ) :=
      fun f N hf hN => mem_weightAtMost_of_le (mul_mem_weightAtMost hYMem10 (frobeniusLift_mem_weight_one_of_degree_le f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (sum_product_of_injective_placement (j + 1), i))) ^ g (j + 1)} ⊔ relationSpace p K (m + 1) k r ⊔
        Submodule.span K {Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G j)}) * weightAtMost p (fun _ : ι × Fin d => m + 1) K 1 (levelStepCount : ℝ)
    rw [hWeightAtSucc, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have hFrobeniusCompatibility := congrArg (wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K) hRecursion2
    simp only [map_add, map_mul, map_pow, map_prod, frobeniusLift_C2] at hFrobeniusCompatibility
    have key : (M₀ ^ G (j + 2)) • (Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G (j + 1))) =
        Y * wittFrobeniusSubstitution p _ K (renamedStageProduct a cc h δ G j) * wittFrobeniusSubstitution p _ K A +
        (∏ i, wittFrobeniusSubstitution p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * wittFrobeniusSubstitution p _ K B) +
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

end ArithmeticCore.Roth2.Subspace2.ProductNullSpace

namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory

theorem product_null_space_closure : FrobeniusMonomialNullMembership := by
  intro p _ ι κ _ _ _ d m k levelStepCount integerShift kY r sum_product_of_injective_placement τ γ g G a cc s₀ t₀ M₀ Y epsilon2 h δ hd _ hM hτ hst hKLe hk hrel hh hYMem10 hMapY hOneLeF
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hM' : ((M₀ : ℤ) : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M₀).1 e)
  exact ProductNullSpace.exists_mul_frobeniusLift_mem_productNullSpace hd hM' hτ hst hKLe hk hrel hh hYMem10 hMapY hOneLeF

end ArithmeticCore.Roth2.Subspace2
