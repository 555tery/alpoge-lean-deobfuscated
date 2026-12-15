/- Reading edition
Combines finite multiplicative support of nonarchimedean coordinate suprema with local
inequalities to bound one logarithmic height in terms of another.
-/

module
public import P.Arithmetic.L.LocalTangentDeterminantEstimates

public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open _root_.Height AdmissibleAbsValues

theorem finite_mul_support_nonarch_sup {F : Type*} [Field F] [AdmissibleAbsValues F] {ι : Type*} [Finite ι]
    {x : ι → F} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  refine (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    fun i hi ↦ hasFiniteMulSupport (K := F) hi).subset ?_
  intro v hWitness
  by_contra h
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not, Set.mem_ofPred_eq] at h
  apply hWitness
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le i₀ (h i₀ hi₀).ge)
  rcases eq_or_ne (x i) 0 with h0 | h0
  · simp [h0]
  · exact (h i h0).le

theorem height_bound_of_local_inequalities2 : HeightBoundFromLocalInequalities := by
  intro F _ _ c hc hSupport24
  have hC : 1 ≤ (archAbsVal.map c).prod * ∏ᶠ v : nonarchAbsVal (K := F), c v :=
    one_le_mul_of_one_le_of_one_le (Multiset.one_le_prod_map fun v _ ↦ hc v) (one_le_finprod fun v ↦ hc v)
  refine ⟨Real.log ((archAbsVal.map c).prod * ∏ᶠ v : nonarchAbsVal (K := F), c v), ?_⟩
  intro α β γ δ κ π _ _ u w Z P hu hw hloc
  have hCNonneg := Real.log_nonneg hC
  rcases eq_or_ne Z 0 with rfl | hDataZ
  · rw [logHeight_zero, mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logHeight_nonneg P)) hCNonneg
  have hMBound4 : ∀ v : AbsoluteValue F ℝ, 0 < ⨆ i, v (Z i) := fun v ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hDataZ
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hAux8 : ∀ v : AbsoluteValue F ℝ, 0 ≤ ⨆ i, v (P i) := fun v ↦ Real.iSup_nonneg fun i ↦ v.nonneg _
  have hPDelta : P ≠ 0 ∨ δ = 0 := by
    by_contra! h
    obtain ⟨v, hWitness⟩ := Multiset.card_pos_iff_exists_mem.mp (NumberField.totalWeight_pos F)
    have h₁ := hloc v (Or.inl hWitness)
    rw [h.1] at h₁
    simp only [Pi.zero_apply, map_zero, Real.iSup_const_zero, zero_pow h.2, mul_zero] at h₁
    exact h₁.not_gt (mul_pos (pow_pos (v.pos hu) _) (pow_pos (hMBound4 v) _))
  have hProductAux5 : ((archAbsVal.map fun v ↦ ⨆ i, v (P i)).prod *
      ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (P i)) ^ δ = mulHeight P ^ δ := by
    rcases hPDelta with hP | rfl
    · rw [mulHeight_eq hP]
    · simp
  have hFiniteSupport3 : (fun v : nonarchAbsVal (K := F) ↦ (⨆ i, v.val (P i)) ^ δ).HasFiniteMulSupport := by
    rcases hPDelta with hP | rfl
    · exact (finite_mul_support_nonarch_sup hP).pow δ
    · simp [Function.HasFiniteMulSupport]
  have hc' : (fun v : nonarchAbsVal (K := F) ↦ c v).HasFiniteMulSupport := hSupport24
  have hProdPow2 : (∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (P i)) ^ δ =
      ∏ᶠ v : nonarchAbsVal (K := F), (⨆ i, v.val (P i)) ^ δ := by
    rcases hPDelta with hP | rfl
    · exact finprod_pow (finite_mul_support_nonarch_sup hP) δ
    · simp
  have hu' := hasFiniteMulSupport (K := F) hu
  have hw' := hasFiniteMulSupport (K := F) hw
  have hZ' := finite_mul_support_nonarch_sup hDataZ
  have hA : (archAbsVal.map fun v ↦ v u ^ α * (⨆ i, v (Z i)) ^ β).prod ≤
      (archAbsVal.map fun v ↦ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ).prod :=
    Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ mul_nonneg (pow_nonneg (v.nonneg _) _) (pow_nonneg (hMBound4 v).le _))
      fun v hWitness ↦ hloc v (Or.inl hWitness)
  have hN : ∏ᶠ v : nonarchAbsVal (K := F), v.val u ^ α * (⨆ i, v.val (Z i)) ^ β ≤
      ∏ᶠ v : nonarchAbsVal (K := F), c v * v.val w ^ γ * (⨆ i, v.val (P i)) ^ δ :=
    finprod_le_finprod₀ ((hu'.pow α).mul (hZ'.pow β))
      (fun v ↦ mul_nonneg (pow_nonneg (v.val.nonneg _) _) (pow_nonneg (hMBound4 v.val).le _))
      ((hc'.mul (hw'.pow γ)).mul hFiniteSupport3) fun v ↦ hloc v.val (Or.inr v.prop)
  have key : mulHeight Z ^ β ≤ ((archAbsVal.map c).prod * ∏ᶠ v : nonarchAbsVal (K := F), c v) * mulHeight P ^ δ := by
    calc mulHeight Z ^ β
        = ((archAbsVal.map (· u)).prod * ∏ᶠ v : nonarchAbsVal (K := F), v.val u) ^ α * mulHeight Z ^ β := by
          rw [product_formula hu, one_pow, one_mul]
      _ = (archAbsVal.map fun v ↦ v u ^ α * (⨆ i, v (Z i)) ^ β).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), v.val u ^ α * (⨆ i, v.val (Z i)) ^ β := by
          rw [mulHeight_eq hDataZ, Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow,
            finprod_mul_distrib (f := fun v : nonarchAbsVal (K := F) ↦ v.val u ^ α)
              (g := fun v ↦ (⨆ i, v.val (Z i)) ^ β) (hu'.pow α) (hZ'.pow β), ← finprod_pow hu', ← finprod_pow hZ']
          ring
      _ ≤ (archAbsVal.map fun v ↦ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ).prod *
          ∏ᶠ v : nonarchAbsVal (K := F), c v * v.val w ^ γ * (⨆ i, v.val (P i)) ^ δ :=
        mul_le_mul hA hN (finprod_nonneg fun v ↦ mul_nonneg (pow_nonneg (v.val.nonneg _) _)
          (pow_nonneg (hMBound4 v.val).le _)) (Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
            exact mul_nonneg (mul_nonneg (zero_le_one.trans (hc v)) (pow_nonneg (v.nonneg _) _))
              (pow_nonneg (hAux8 v) _))
      _ = ((archAbsVal.map c).prod * ∏ᶠ v : nonarchAbsVal (K := F), c v) *
          ((archAbsVal.map (· w)).prod * ∏ᶠ v : nonarchAbsVal (K := F), v.val w) ^ γ *
          ((archAbsVal.map fun v ↦ ⨆ i, v (P i)).prod *
            ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val (P i)) ^ δ := by
          rw [Multiset.prod_map_mul, Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow,
            finprod_mul_distrib (f := fun v : nonarchAbsVal (K := F) ↦ c v * v.val w ^ γ)
              (g := fun v ↦ (⨆ i, v.val (P i)) ^ δ) (hc'.mul (hw'.pow γ)) hFiniteSupport3,
            finprod_mul_distrib (f := fun v : nonarchAbsVal (K := F) ↦ c v) (g := fun v ↦ v.val w ^ γ) hc'
              (hw'.pow γ), ← finprod_pow hw', ← hProdPow2]
          ring
      _ = ((archAbsVal.map c).prod * ∏ᶠ v : nonarchAbsVal (K := F), c v) * mulHeight P ^ δ := by
          rw [product_formula hw, one_pow, mul_one, hProductAux5]
  have hpos : 0 < mulHeight Z ^ β := pow_pos (mulHeight_pos Z) β
  have := Real.log_le_log hpos key
  rw [Real.log_mul (by positivity) (pow_pos (mulHeight_pos P) δ).ne', Real.log_pow, Real.log_pow] at this
  simpa only [logHeight, add_comm] using this

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
