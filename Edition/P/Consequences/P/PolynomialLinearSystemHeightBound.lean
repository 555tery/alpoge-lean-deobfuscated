/- Reading edition
Combines local polynomial evaluation and determinant estimates with multiplicative height
inequalities to bound solutions of nonsingular linear systems whose entries are evaluated
integer polynomials.
-/

module
public import P.Consequences.H.HeightWindowCoverAndDifferentialBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults

namespace PolynomialLinearSystemHeight

open NumberField Height Real Module MvPolynomial Heights7 ArithmeticCore.V.Vojta AdmissibleAbsValues

variable {K : Type} [Field K]

private lemma abs_int_cast_le_nat_abs (v : AbsoluteValue K ℝ) (k : ℤ) : v (k : K) ≤ k.natAbs := by
  have hNatLe : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hNatLe m
  · simpa [map_neg_eq_map] using hNatLe m

private lemma abs_monomial_le_prod_max_pow {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b) {s : κ →₀ ℕ} (hs : s ∈ Q.support)
    (z : κ → K) : v (∏ i ∈ s.support, z i ^ s i) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  classical
  have hBound : ∀ i, s i ≤ b := by
    intro i
    refine le_trans ?_ ((le_totalDegree hs).trans hQ)
    by_cases hi : i ∈ s.support
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  rw [map_prod]
  calc ∏ i ∈ s.support, v (z i ^ s i) ≤ ∏ i ∈ s.support, max (v (z i)) 1 ^ b := by
        refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
        rw [map_pow]
        calc v (z i) ^ s i ≤ max (v (z i)) 1 ^ s i :=
              pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
          _ ≤ max (v (z i)) 1 ^ b := pow_le_pow_right₀ (le_max_right _ _) (hBound i)
    _ ≤ ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.prod_sdiff (Finset.subset_univ s.support)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _))

private lemma abs_aeval_le_of_bounded {κ : Type} [Fintype κ] (v : AbsoluteValue K ℝ) {b : ℕ}
    {Q : MvPolynomial κ ℤ} (hQ : Bounded2 b Q) (z : κ → K) :
    v (aeval z Q) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  calc v (∑ s ∈ Q.support, algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i)
      ≤ ∑ s ∈ Q.support, v (algebraMap ℤ K (Q.coeff s) * ∏ i ∈ s.support, z i ^ s i) :=
        v.sum_le _ _
    _ ≤ ∑ s ∈ Q.support, ((Q.coeff s).natAbs : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [map_mul, eq_intCast]
        exact mul_le_mul (abs_int_cast_le_nat_abs v _) (abs_monomial_le_prod_max_pow v hQ.1 hs z) (v.nonneg _)
          (by positivity)
    _ = ((∑ s ∈ Q.support, (Q.coeff s).natAbs : ℕ) : ℝ) * ∏ c, max (v (z c)) 1 ^ b := by
        rw [← Finset.sum_mul]
        push_cast
        rfl
    _ ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b := by
        gcongr
        exact_mod_cast hQ.2

private lemma nonarch_aeval_le_prod_max_pow {κ : Type} [Fintype κ] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {b : ℕ} {Q : MvPolynomial κ ℤ} (hQ : Q.totalDegree ≤ b)
    (z : κ → K) : v (aeval z Q) ≤ ∏ c, max (v (z c)) 1 ^ b := by
  rw [aeval_def, eval₂_eq]
  rcases Q.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    positivity
  refine (hWitness.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun s hs => ?_)
  rw [map_mul, eq_intCast]
  calc v (Q.coeff s : K) * v (∏ i ∈ s.support, z i ^ s i)
      ≤ 1 * ∏ c, max (v (z c)) 1 ^ b :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (f := ⇑v) (by simp) (map_one v)
          (fun a => map_neg_eq_map v a) hWitness) (abs_monomial_le_prod_max_pow v hQ hs z) (v.nonneg _) zero_le_one
    _ = ∏ c, max (v (z c)) 1 ^ b := one_mul _

private lemma abs_perm_sign_eq_one {n : ℕ} (v : AbsoluteValue K ℝ) (σ : Equiv.Perm (Fin n)) :
    v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma abs_det_le_factorial_mul_pow4 {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    {B : ℝ} (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ n.factorial * B ^ n := by
  rw [Matrix.det_apply']
  calc v (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin n), v (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [map_mul, abs_perm_sign_eq_one, one_mul, map_prod]
        calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
              Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
          _ = B ^ n := by simp
    _ = n.factorial * B ^ n := by simp [Fintype.card_perm]

private lemma nonarch_det_le_pow {n : ℕ} {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) (A : Matrix (Fin n) (Fin n) K) {B : ℝ}
    (hA : ∀ i j, v (A i j) ≤ B) : v A.det ≤ B ^ n := by
  rw [Matrix.det_apply']
  refine (hWitness.apply_sum_le_sup Finset.univ_nonempty).trans
    (Finset.sup'_le _ _ fun σ _ => ?_)
  rw [map_mul, abs_perm_sign_eq_one, one_mul, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, B :=
        Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _
    _ = B ^ n := by simp

private lemma abs_updateCol_entry_le {n : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin n) (Fin n) K)
    (i : Fin n) (e : Fin n → K) (he : ∀ l, v (e l) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hA : ∀ l k, v (A l k) ≤ B) (l k : Fin n) : v (A.updateCol i e l k) ≤ B := by
  rw [Matrix.updateCol_apply]
  split_ifs
  · exact (he l).trans hB
  · exact hA l k

variable [AdmissibleAbsValues K]

private lemma finiteMulSupport_max_pow (x : K) (D : ℕ) :
    (fun v : nonarchAbsVal (K := K) => max (v.val x) 1 ^ D).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine Set.Finite.subset (AdmissibleAbsValues.hasFiniteMulSupport hx) fun v hWitness => ?_
  rw [Function.mem_mulSupport] at hWitness ⊢
  intro h
  apply hWitness
  simp [h]

private lemma finiteMulSupport_coordinate_sup {ι : Type} [Finite ι] {y : ι → K} (hy : y ≠ 0) :
    (fun v : nonarchAbsVal (K := K) => ⨆ j, v.val (y j)).HasFiniteMulSupport := by
  obtain ⟨j₀, hyNe⟩ := Function.ne_iff.mp hy
  have hfin : (⋃ j : {j // y j ≠ 0},
      Function.mulSupport fun v : nonarchAbsVal (K := K) => v.val (y j)).Finite :=
    Set.finite_iUnion fun j => AdmissibleAbsValues.hasFiniteMulSupport j.prop
  refine hfin.subset fun v hWitness => ?_
  by_contra hnot
  have h1 : ∀ j, y j ≠ 0 → v.val (y j) = 1 := fun j hj => by
    by_contra h
    exact hnot (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, Function.mem_mulSupport.mpr h⟩)
  apply Function.mem_mulSupport.mp hWitness
  have : Nonempty ι := ⟨j₀⟩
  refine le_antisymm (ciSup_le fun j => ?_) ?_
  · rcases eq_or_ne (y j) 0 with h | h
    · simp [h]
    · exact (h1 j h).le
  · exact le_ciSup_of_le (Finite.bddAbove_range _) j₀ (h1 j₀ hyNe).ge

private lemma mulHeight_le_of_local_bounds {ι κ : Type} [Finite ι] [Fintype κ] (y : ι → K)
    (z : κ → K) {C : ℝ} (hC : 1 ≤ C) (D : ℕ)
    (hSup4 : ∀ v : AbsoluteValue K ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D)
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D) :
    mulHeight y ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
  have hR : 1 ≤ C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (Finset.one_le_prod₀ fun c _ => one_le_pow₀ (one_le_mulHeight₁ _))
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using hR
  have : Nonempty ι := (Function.ne_iff.mp hy).nonempty
  have hFiniteSupport : ∀ c, (fun v : nonarchAbsVal (K := K) => max (v.val (z c)) 1).HasFiniteMulSupport :=
    fun c => by simpa using finiteMulSupport_max_pow (z c) 1
  have hProdFiniteSupport : (fun v : nonarchAbsVal (K := K) =>
      ∏ c, max (v.val (z c)) 1 ^ D).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.prod (fun c => finiteMulSupport_max_pow (z c) D) _
  have e1 : (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod =
      C ^ totalWeight K * ∏ c, (archAbsVal.map fun v => max (v (z c)) 1).prod ^ D := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [Multiset.prod_map_pow, totalWeight]
  have e2 : ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D =
      ∏ c, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z c)) 1) ^ D := by
    rw [finprod_prod_comm _ _ fun c _ => finiteMulSupport_max_pow (z c) D]
    exact Finset.prod_congr rfl fun c _ => (finprod_pow (hFiniteSupport c) D).symm
  rw [mulHeight_eq hy]
  calc (archAbsVal.map fun v => ⨆ j, v (y j)).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (y j)
      ≤ (archAbsVal.map fun v => C * ∏ c, max (v (z c)) 1 ^ D).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ c, max (v.val (z c)) 1 ^ D := by
        refine mul_le_mul ?_ ?_ ?_ ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
            fun v _ => ciSup_le (hSup4 v)
        · exact finprod_le_finprod₀ (finiteMulSupport_coordinate_sup hy)
            (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) hProdFiniteSupport
            fun v => ciSup_le (hnon v.val (isNonarchimedean _ v.prop))
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
        · exact Multiset.prod_map_nonneg fun v _ => by positivity
    _ = C ^ totalWeight K * ∏ c, mulHeight₁ (z c) ^ D := by
        rw [e1, e2]
        simp only [Height.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

theorem polynomial_linear_system_height_bound : PolynomialLinearSystemHeightBound := by
  intro F _ _ n b κ _ P hP z t hDetNe hSolution
  set M : Matrix (Fin n) (Fin n) F := Matrix.of fun l i => aeval z (P l i) with hM
  set e : Fin n → F := fun l => if (l : ℕ) = 0 then 1 else 0 with he
  have hMulVecEq : Matrix.mulVec M t = e := by
    ext l
    simp [Matrix.mulVec, dotProduct, hM, he, hSolution l]
  have hCramer : Matrix.cramer M e = M.det • t := by
    have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hDetNe)
    apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hMulVecEq]
  let y : Fin (n + 1) → F := Fin.cons M.det fun i => (M.updateCol i e).det
  have hy : y = M.det • (Fin.cons 1 t : Fin (n + 1) → F) := by
    ext j
    cases j using Fin.cases with
    | zero => simp [y]
    | succ i =>
      have := congrFun hCramer i
      rw [Matrix.cramer_apply] at this
      simp [y, this]
  have hAbsLeOne : ∀ v : AbsoluteValue F ℝ, ∀ l, v (e l) ≤ 1 := by
    intro v l
    simp only [he]
    split_ifs <;> simp
  set D := b * n with hD
  set C : ℝ := (n.factorial : ℝ) * 2 ^ D with hSum14
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by exact_mod_cast n.factorial_pos)
    (one_le_pow₀ one_le_two)
  have hMb : ∀ v : AbsoluteValue F ℝ, 1 ≤ ∏ c, max (v (z c)) 1 ^ b :=
    fun v => Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_right _ _)
  have hProdPowEq : ∀ v : AbsoluteValue F ℝ,
      (∏ c, max (v (z c)) 1 ^ b) ^ n = ∏ c, max (v (z c)) 1 ^ D := by
    intro v
    rw [← Finset.prod_pow]
    simp_rw [← pow_mul]
    rfl
  have hSup4 : ∀ v : AbsoluteValue F ℝ, ∀ j, v (y j) ≤ C * ∏ c, max (v (z c)) 1 ^ D := by
    intro v j
    have hB : 1 ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (hMb v)
    have hEntryBound : ∀ l i, v (M l i) ≤ 2 ^ b * ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => abs_aeval_le_of_bounded v (hP l i) z
    have key : v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := by
      cases j using Fin.cases with
      | zero => simpa [y] using abs_det_le_factorial_mul_pow4 v M hEntryBound
      | succ i =>
        simpa [y] using abs_det_le_factorial_mul_pow4 v _ (abs_updateCol_entry_le v M i e (hAbsLeOne v) hB hEntryBound)
    calc v (y j) ≤ n.factorial * (2 ^ b * ∏ c, max (v (z c)) 1 ^ b) ^ n := key
      _ = C * ∏ c, max (v (z c)) 1 ^ D := by
        rw [mul_pow, hProdPowEq, ← pow_mul, hSum14, hD]
        ring
  have hnon : ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → ∀ j,
      v (y j) ≤ ∏ c, max (v (z c)) 1 ^ D := by
    intro v hWitness j
    have hEntryBound : ∀ l i, v (M l i) ≤ ∏ c, max (v (z c)) 1 ^ b :=
      fun l i => nonarch_aeval_le_prod_max_pow hWitness (hP l i).1 z
    rw [← hProdPowEq]
    cases j using Fin.cases with
    | zero => simpa [y] using nonarch_det_le_pow hWitness M hEntryBound
    | succ i =>
      simpa [y] using nonarch_det_le_pow hWitness _
        (abs_updateCol_entry_le v M i e (hAbsLeOne v) (hMb v) hEntryBound)
  have hHeightLemma := mulHeight_le_of_local_bounds y z hC D hSup4 hnon
  have hLogHeightBound : logHeight y ≤ totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
    rw [logHeight_eq_log_mulHeight]
    calc log (mulHeight y) ≤ log (C ^ totalWeight F * ∏ c, mulHeight₁ (z c) ^ D) :=
          log_le_log (mulHeight_pos y) hHeightLemma
      _ = totalWeight F * log C + D * ∑ c, logHeight₁ (z c) := by
          rw [log_mul (by positivity) (by positivity), log_pow,
            log_prod (fun c _ => by positivity)]
          simp [log_pow, logHeight₁_eq_log_mulHeight₁, Finset.mul_sum]
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by
    rw [NumberField.totalWeight_eq_finrank]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCK : n.factorial * 2 ^ D ≤ linearSystemHeightFactor n b := by
    unfold linearSystemHeightFactor
    refine Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ n))
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hD, Nat.mul_comm]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have hDLeFactor : D ≤ linearSystemHeightFactor n b :=
    calc D ≤ 2 ^ D := Nat.lt_two_pow_self.le
      _ ≤ n.factorial * 2 ^ D := Nat.le_mul_of_pos_left _ n.factorial_pos
      _ ≤ linearSystemHeightFactor n b := hCK
  have hLogCLe : log C ≤ linearSystemHeightFactor n b := by
    calc log C ≤ C := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      _ ≤ linearSystemHeightFactor n b := by rw [hSum14]; exact_mod_cast hCK
  have hS0 : 0 ≤ (∑ c, logHeight₁ (z c)) / finrank ℚ F := by positivity
  have hDReal : (D : ℝ) ≤ linearSystemHeightFactor n b := by exact_mod_cast hDLeFactor
  have hcons : logHeight (Fin.cons (α := fun _ => F) 1 t) = logHeight y := by
    rw [hy, logHeight_smul_eq_logHeight _ hDetNe]
  unfold normalizedLogHeight2
  rw [hcons, ← Finset.sum_div]
  calc logHeight y / finrank ℚ F
      ≤ (finrank ℚ F * log C + D * ∑ c, logHeight₁ (z c)) / finrank ℚ F := by
        rw [hw] at hLogHeightBound
        exact div_le_div_of_nonneg_right hLogHeightBound hd.le
    _ = log C + D * ((∑ c, logHeight₁ (z c)) / finrank ℚ F) := by
        field_simp
    _ ≤ linearSystemHeightFactor n b * ((∑ c, logHeight₁ (z c)) / finrank ℚ F + 1) := by
        rw [mul_add, mul_one]
        nlinarith [mul_le_mul_of_nonneg_right hDReal hS0]

end PolynomialLinearSystemHeight

end ArithmeticResults
