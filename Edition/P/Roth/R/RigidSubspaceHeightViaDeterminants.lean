/- Reading edition
Combines house bounds for integral determinants, invariance of height under scaling, and
logarithmic factorial estimates to bound the height of rigid subspaces.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K]

theorem house_prod_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem is_integral_det_and_house_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_prod_le _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _ _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem finite_place_le_one_of_integral3 {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem relative_log_height_eq_mul_height4 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    relativeMultiplicativeHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem affine_height_smul_of_ne_zero {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    absoluteLogProjectiveHeight (c • x) = absoluteLogProjectiveHeight x := by
  unfold absoluteLogProjectiveHeight
  rw [relative_log_height_eq_mul_height4 (smul_ne_zero hc hx), relative_log_height_eq_mul_height4 hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]

theorem affine_height_le_log_of_integral_house_le {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : absoluteLogProjectiveHeight x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, infiniteNorm2 w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have hInfiniteNormNonneg : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm2 w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have hFiniteNormLeOne : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => finite_place_le_one_of_integral3 (h i).1 v) zero_le_one
  have hFiniteNormNonneg : ∀ v : FinitePlace K, 0 ≤ finiteNorm2 v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm2 v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, finiteNorm2 v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs hFiniteNormNonneg (by fun_prop) fun v => hFiniteNormLeOne v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have hFiniteProdNonneg : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v x := finprod_nonneg hFiniteNormNonneg
  have hip : ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hInfiniteNormNonneg w) _)
            fun w _ => pow_le_pow_left₀ (hInfiniteNormNonneg w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : relativeMultiplicativeHeight x ≤ B ^ Module.finrank ℚ K := by
    unfold relativeMultiplicativeHeight
    calc (∏ w : InfinitePlace K, infiniteNorm2 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm2 v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp hFiniteProdNonneg (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have hHeightNonneg : 0 ≤ relativeMultiplicativeHeight x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (hInfiniteNormNonneg w) _) hFiniteProdNonneg
  unfold absoluteLogProjectiveHeight
  rw [div_le_iff₀ hd]
  rcases hHeightNonneg.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (relativeMultiplicativeHeight x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring

theorem log_factorial_mul_power_le {n k N : ℕ} (hk : 1 ≤ k) (hkLeN : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have hNRealPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKRealLeN : (k : ℝ) ≤ n := by exact_mod_cast hkLeN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkLeN
  have hNRealLePow : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have hLogFactorialKLe : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have hLogNLe : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hNRealPos hNRealLePow
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have hLogKLe : Real.log k ≤ n := (Real.log_le_sub_one_of_pos hKRealPos).trans (by linarith)
  have hLogKNonneg2 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans hkLeN)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left hLogNLe hNRealPos.le
        have := mul_le_mul_of_nonneg_left hA hNRealPos.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right hNRealLePow (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring

theorem rigid_subspace_height_bound_of_integral : RigidSubspaceHeightBound := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := wedge2 (submoduleBasisVectors T) with hExpDef
  have hkLeN : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have hOneLeK : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos hkLeN
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have hHouseZero : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have hHouseOne : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold subspaceHeight
  rw [← hExpDef]
  by_cases hω : ω = 0
  · rw [hω]
    refine (affine_height_le_log_of_integral_house_le le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [hHouseZero]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have hOneLeB : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have hEntriesIntegralBound : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (selectedRowMinors L J I) ∧ house (selectedRowMinors L J I) ≤ B₁ := by
    intro J I
    have h := is_integral_det_and_house_le
      (Matrix.of fun a b : Fin k => L (J b) (fixedCardSubsetEnumeration n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (fixedCardSubsetEnumeration n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => selectedRowMinors L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => selectedRowMinors L J.1
  have hmem : ∀ z, z ∈ wedgeConstraintSpace L ω ↔
      ∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ ω = 0 → selectedRowMinors L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have hKerEq : LinearMap.ker F.mulVecLin = wedgeConstraintSpace L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J hIndexJ
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have hFinrankEqOne : Module.finrank K (wedgeConstraintSpace L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [hKerEq, hFinrankEqOne, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, hLinearIndependent, hSpanEq⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card hSpanEq
    rw [Subtype.range_coe, hLinearIndependent] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, hSingleNotMemSpan⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨hSpanEq, by rw [Subtype.range_coe, hLinearIndependent]; exact hSingleNotMemSpan⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have hDetNeZero : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have hMulVecApply : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [hMulVecApply, Equiv.apply_symm_apply] at h1
    have hSomeNeNone : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, hSomeNeNone] using h1
  have hVCoordEqDet : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [hMulVecApply, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have hVNeZero : v ≠ 0 := fun h => hDetNeZero (by rw [← hVCoordEqDet, h, Pi.zero_apply])
  have hSpanDotZero : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have hVMem : v ∈ wedgeConstraintSpace L ω := by
    rw [hmem]
    intro J hIndexJ
    apply hSpanDotZero
    rw [hLinearIndependent]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIndexJ⟩⟩, rfl⟩
  rw [hR] at hVMem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hVMem
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hVNeZero (by rw [← hc, zero_smul])
  rw [← affine_height_smul_of_ne_zero hω hc0, hc]
  have hZeroOneIntegralBound : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [hHouseZero]; linarith⟩
    · exact ⟨isIntegral_one, by rw [hHouseOne]; exact hOneLeB⟩
  have hGIntegralBound : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply hZeroOneIntegralBound
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact hEntriesIntegralBound J.1 j
  have hVIntegralBound : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := is_integral_det_and_house_le (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply hZeroOneIntegralBound
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact hGIntegralBound (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have hOneLeFactorialMul : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hOneLeB)
  exact (affine_height_le_log_of_integral_house_le hOneLeFactorialMul hVIntegralBound).trans
      (log_factorial_mul_power_le hOneLeK hkLeN hN1 hN2 hh)

end ArithmeticCore.Roth2.Subspace2
