/- Reading edition
Constructs bounded multilinear residue representations and a trace-dual basis with
explicit house bounds whose products with elements of the different are integral.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.B.BooleanSelectorsForResidueClasses
import P.NumberFields.F.FractionalIdealLatticeApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module PrincipalQuotientGenerators

private def flattenTriple {R : Type} {D : ℕ} (s : Fin 3 → Fin D → R) : Fin (3 * D) → R :=
  fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

section Combinatorics
variable {R : Type} [CommRing R]

private lemma exists_binary_subset_equiv (D : ℕ) :
    ∃ e : Finset (Fin D) ≃ Fin (2 ^ D), ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ) := by
  let ind : Finset (Fin D) ≃ (Fin D → Fin 2) :=
    { toFun := fun B i => if i ∈ B then 1 else 0
      invFun := fun f => Finset.univ.filter fun i => f i = 1
      left_inv := fun B => by ext i; by_cases h : i ∈ B <;> simp [h]
      right_inv := fun f => by
        funext i
        by_cases h : f i = 1
        · simp [h]
        · have h0 : f i = 0 := by omega
          simp [h0] }
  refine ⟨ind.trans finFunctionFinEquiv, fun B => ?_⟩
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  simp only [ind, Equiv.coe_fn_mk]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [hi.2]

private lemma exists_flattened_value_coeffs {D : ℕ} (s : Fin 3 → Fin D → R)
    (C : (Fin 3 → Finset (Fin D)) → ℤ) :
    ∃ c : Finset (Fin (3 * D)) → ℤ, (∀ J, ∃ f, c J = C f) ∧
      value2 (flattenTriple s) c = ∑ f, (C f : R) * ∏ b, ∏ j ∈ f b, s b j := by
  let ψ : (Fin 3 → Finset (Fin D)) ≃ Finset (Fin (3 * D)) :=
    { toFun := fun f => Finset.univ.filter fun i =>
        (finProdFinEquiv.symm i).2 ∈ f (finProdFinEquiv.symm i).1
      invFun := fun J b => Finset.univ.filter fun j => finProdFinEquiv (b, j) ∈ J
      left_inv := fun f => by
        funext b; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      right_inv := fun J => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Prod.mk.eta, Equiv.apply_symm_apply] }
  refine ⟨fun J => C (ψ.symm J), fun J => ⟨_, rfl⟩, ?_⟩
  unfold value2
  rw [← ψ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  simp only [squarefreeMonomialDerivative, Finset.empty_subset, ite_true, Finset.sdiff_empty]
  calc ∏ x ∈ ψ f, flattenTriple s x = ∏ x, if x ∈ ψ f then flattenTriple s x else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∏ p : Fin 3 × Fin D, if p.2 ∈ f p.1 then s p.1 p.2 else 1 :=
        (Fintype.prod_equiv finProdFinEquiv _ _ fun p => by
          simp only [ψ, flattenTriple, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.symm_apply_apply]).symm
    _ = ∏ b, ∏ j, if j ∈ f b then s b j else 1 := Fintype.prod_prod_type _
    _ = ∏ b, ∏ j ∈ f b, s b j := by
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter]

private def tripleEquivFinThree (α : Type) : α × α × α ≃ (Fin 3 → α) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma indicator_product_eq_superset_sum {D : ℕ} (u : Fin D → R) (g : Finset (Fin D)) :
    leadingCoefficientSpace u g = ∑ L ∈ Finset.univ.filter (g ⊆ ·), (-1 : R) ^ (L \ g).card * ∏ i ∈ L, u i := by
  have h1 : ∏ i ∈ gᶜ, (1 - u i) = ∑ t ∈ gᶜ.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, u i := by
    have := Finset.prod_add (fun i => -u i) (fun _ => (1 : R)) gᶜ
    simp only [Finset.prod_const_one, mul_one] at this
    rw [show (∏ i ∈ gᶜ, (1 - u i)) = ∏ i ∈ gᶜ, (-u i + 1) from
      Finset.prod_congr rfl fun i _ => by ring, this]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_neg]
  rw [leadingCoefficientSpace, h1, Finset.mul_sum]
  refine Finset.sum_nbij' (fun t => g ∪ t) (fun L => L \ g) ?_ ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro L _
    simp [Finset.subset_compl_iff_disjoint_right, Finset.sdiff_disjoint]
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    exact Finset.union_sdiff_cancel_left hd
  · intro L hL
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hL).2
  · intro t ht
    have hd : Disjoint g t :=
      (Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powerset.mp ht)).symm
    rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd]
    ring

private lemma three_block_sum_eq_indicator_sum {D : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (u : Fin D → R) (θ h : R) (N : Finset (Fin D) → Fin (2 ^ D) → Fin (2 ^ D) → ℤ)
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) :
    ∑ f : Fin 3 → Finset (Fin D),
      ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card * N g (e (f 1)) (e (f 2)) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, h ^ 2 ^ (j : ℕ)) =
      ∑ g, leadingCoefficientSpace u g * ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D),
        (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) := by
  have hProdPow : ∀ (x : R) (B : Finset (Fin D)), ∏ j ∈ B, x ^ 2 ^ (j : ℕ) = x ^ (e B : ℕ) := by
    intro x B
    rw [Finset.prod_pow_eq_pow_sum, he]
  have hS : ∀ g, ∑ k : Fin (2 ^ D), ∑ l : Fin (2 ^ D), (N g k l : R) * θ ^ (k : ℕ) * h ^ (l : ℕ) =
      ∑ B, ∑ C, (N g (e B) (e C) : R) * θ ^ (e B : ℕ) * h ^ (e C : ℕ) := by
    intro g
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun B _ => (e.sum_comp _).symm
  simp_rw [hS, indicator_product_eq_superset_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun L => L.powerset) (fun g L => by simp)]
  rw [← (tripleEquivFinThree (Finset (Fin D))).sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [hProdPow]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_comm (s := A.powerset)]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun g _ => ?_
  have h0 : tripleEquivFinThree (Finset (Fin D)) (A, B, C) 0 = A := rfl
  have h1 : tripleEquivFinThree (Finset (Fin D)) (A, B, C) 1 = B := rfl
  have h2 : tripleEquivFinThree (Finset (Fin D)) (A, B, C) 2 = C := rfl
  rw [h0, h1, h2]
  ring

private lemma sum_base_digits_mul_pow (H K n : ℕ) (hn : n < H ^ K) :
    ∑ l : Fin K, n / H ^ (l : ℕ) % H * H ^ (l : ℕ) = n := by
  have h := finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin (H ^ K)))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private lemma three_block_digits_eq_polynomial_sum {R : Type} [CommRing R] {D H : ℕ} (e : Finset (Fin D) ≃ Fin (2 ^ D))
    (he : ∀ B, (e B : ℕ) = ∑ j ∈ B, 2 ^ (j : ℕ)) (u : Fin D → R) (θ : R)
    (P' : Finset (Fin D) → ℕ → ℕ) (hlt : ∀ g k, P' g k < H ^ 2 ^ D) :
    ∑ f : Fin 3 → Finset (Fin D), ((∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
        ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : R) *
        ((∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) * ∏ j ∈ f 2, (H : R) ^ 2 ^ (j : ℕ)) =
      ∑ g, leadingCoefficientSpace u g * ∑ k : Fin (2 ^ D), (P' g k : R) * θ ^ (k : ℕ) := by
  rw [three_block_sum_eq_indicator_sum e u θ (H : R) (fun g k l => ((P' g k / H ^ (l : ℕ) % H : ℕ) : ℤ)) he]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h' : ((∑ l : Fin (2 ^ D), P' g k / H ^ (l : ℕ) % H * H ^ (l : ℕ) : ℕ) : R) =
      (P' g k : R) := by
    rw [sum_base_digits_mul_pow H (2 ^ D) _ (hlt g k)]
  rw [← h', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring

end Combinatorics

theorem bounded_residue_encoding_by_digits : boundedResidueLiftStatement := by
  intro F _ _ a A ha hA
  obtain ⟨u, θ, hgen⟩ := exists_selector_power_representation a ha
  obtain ⟨M, hMBound, haM, hMRel⟩ := exists_pos_nat_multiple_le_house_pow a ha
  obtain ⟨e, he⟩ := exists_binary_subset_equiv (dual_core_variant F)
  set H : ℕ := ⌊Real.exp A⌋₊ + 1 with hH
  have hExpLtH : Real.exp A < H := by rw [hH]; push_cast; exact Nat.lt_floor_add_one _
  have hHSubLeExp : (H : ℝ) - 1 ≤ Real.exp A := by
    rw [hH]; push_cast; simpa using Nat.floor_le (Real.exp_pos A).le
  have hFinrankLe : (finrank ℚ F) ≤ 2 ^ (dual_core_variant F) := finrank_le_two_pow_selector_count
  have hFinrankNeZero : (finrank ℚ F) ≠ 0 := (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hMLtPow : M < H ^ 2 ^ (dual_core_variant F) := by
    have h1 : (M : ℝ) < (H : ℝ) ^ (finrank ℚ F) := by
      refine hMRel.trans_lt ?_
      have h0 : 0 ≤ house (a : F) := house_nonneg _
      exact (pow_le_pow_left₀ h0 hA (finrank ℚ F)).trans_lt
        (pow_lt_pow_left₀ hExpLtH (Real.exp_pos A).le hFinrankNeZero)
    have h2 : (H : ℝ) ^ (finrank ℚ F) ≤ (H : ℝ) ^ 2 ^ (dual_core_variant F) :=
      pow_le_pow_right₀
        (by rw [hH]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊Real.exp A⌋₊]) hFinrankLe
    exact_mod_cast h1.trans_le h2
  let s' : Fin 3 → Fin (dual_core_variant F) → 𝓞 F :=
    ![u, fun j => θ ^ 2 ^ (j : ℕ), fun j => (H : 𝓞 F) ^ 2 ^ (j : ℕ)]
  have hReduce : ∀ b j, ∃ z : 𝓞 F, a ∣ s' b j - z ∧
      house (z : F) ≤ idealApproximationConstant F * house (a : F) :=
    fun b j => exists_curve_representation a (s' b j) ha
  choose s hSSpec12 hSBound9 using hReduce
  have hμ : 0 ≤ idealApproximationConstant F := by unfold idealApproximationConstant; positivity
  refine ⟨flattenTriple s, fun i => (hSBound9 _ _).trans (mul_le_mul_of_nonneg_left hA hμ), ?_⟩
  intro x
  obtain ⟨P, hP⟩ := hgen x
  let paddedCoeffs : Finset (Fin (dual_core_variant F)) → ℕ → ℤ := fun g k => if k < (finrank ℚ F) then P g k else 0
  let P' : Finset (Fin (dual_core_variant F)) → ℕ → ℕ := fun g k => (paddedCoeffs g k % (M : ℤ)).toNat
  have hPadLt : ∀ g k, P' g k < H ^ 2 ^ (dual_core_variant F) := by
    intro g k
    have h1 : paddedCoeffs g k % (M : ℤ) < M := Int.emod_lt_of_pos _ (by exact_mod_cast hMBound)
    have h2 : 0 ≤ paddedCoeffs g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hMBound.ne')
    refine lt_trans ?_ hMLtPow
    simp only [P']
    omega
  let C : (Fin 3 → Finset (Fin (dual_core_variant F))) → ℤ := fun f =>
    ∑ g ∈ (f 0).powerset, (-1) ^ (f 0 \ g).card *
      ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ)
  obtain ⟨c, hCSpec, hCBound⟩ := exists_flattened_value_coeffs s C
  refine ⟨c, ?_, ?_⟩
  · have hq : ∀ y z : 𝓞 F, a ∣ y - z ↔
        Ideal.Quotient.mk (Ideal.span {a}) y = Ideal.Quotient.mk (Ideal.span {a}) z := by
      intro y z; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hP' : ∀ g k, Ideal.Quotient.mk (Ideal.span {a}) (P' g k : 𝓞 F) =
        Ideal.Quotient.mk (Ideal.span {a}) (paddedCoeffs g k : 𝓞 F) := by
      intro g k
      rw [← hq]
      have h2 : 0 ≤ paddedCoeffs g k % (M : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hMBound.ne')
      have h3 : ((P' g k : ℕ) : ℤ) = paddedCoeffs g k % (M : ℤ) := Int.toNat_of_nonneg h2
      have h5 : ((P' g k : ℕ) : 𝓞 F) = ((paddedCoeffs g k % (M : ℤ) : ℤ) : 𝓞 F) := by
        rw [← h3]; push_cast; rfl
      have h4 : (P' g k : 𝓞 F) - (paddedCoeffs g k : 𝓞 F) =
          (M : 𝓞 F) * ((-(paddedCoeffs g k / (M : ℤ)) : ℤ) : 𝓞 F) := by
        rw [h5, Int.emod_def]; push_cast; ring
      rw [h4]; exact Dvd.dvd.mul_right haM _
    have hs' : ∀ b j, Ideal.Quotient.mk (Ideal.span {a}) (s b j) =
        Ideal.Quotient.mk (Ideal.span {a}) (s' b j) :=
      fun b j => ((hq _ _).mp (hSSpec12 b j)).symm
    have h2 : ∀ f : Fin 3 → Finset (Fin (dual_core_variant F)), ∏ b, ∏ j ∈ f b, s' b j =
        (∏ j ∈ f 0, u j) * (∏ j ∈ f 1, θ ^ 2 ^ (j : ℕ)) *
          ∏ j ∈ f 2, (H : 𝓞 F) ^ 2 ^ (j : ℕ) := by
      intro f; rw [Fin.prod_univ_three]; rfl
    have h4 : ∀ g, ∑ k : Fin (2 ^ (dual_core_variant F)), (paddedCoeffs g k : 𝓞 F) * θ ^ (k : ℕ) =
        ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k := by
      intro g
      rw [Fin.sum_univ_eq_sum_range (fun k => (paddedCoeffs g k : 𝓞 F) * θ ^ k) (2 ^ (dual_core_variant F))]
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hFinrankLe)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp [paddedCoeffs, Finset.mem_range.mp hk]
      · intro k _ hk
        have : ¬ k < (finrank ℚ F) := fun h => hk (Finset.mem_range.mpr h)
        simp [paddedCoeffs, this]
    have hsum := three_block_digits_eq_polynomial_sum e he u θ P' hPadLt
    have hQuotEq : Ideal.Quotient.mk (Ideal.span {a})
        (∑ f : Fin 3 → Finset (Fin (dual_core_variant F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
        Ideal.Quotient.mk (Ideal.span {a})
          (∑ g, leadingCoefficientSpace u g * ∑ k ∈ Finset.range (finrank ℚ F), (P g k : 𝓞 F) * θ ^ k) := by
      have h7 : Ideal.Quotient.mk (Ideal.span {a})
          (∑ f : Fin 3 → Finset (Fin (dual_core_variant F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s b j) =
          Ideal.Quotient.mk (Ideal.span {a})
            (∑ f : Fin 3 → Finset (Fin (dual_core_variant F)), (C f : 𝓞 F) * ∏ b, ∏ j ∈ f b, s' b j) := by
        simp only [map_sum, map_mul, map_prod, hs']
      rw [h7]
      simp only [h2]
      rw [hsum]
      simp only [← h4]
      simp only [map_sum, map_mul, map_pow, hP']
    rw [hq, hCBound, hQuotEq]
    exact (Ideal.Quotient.eq.mpr hP)
  · intro J
    obtain ⟨f, hf⟩ := hCSpec J
    rw [hf]
    have hHPos : 0 < H := by rw [hH]; omega
    have hTermBound : ∀ g ∈ (f 0).powerset,
        |(((-1) ^ (f 0 \ g).card * ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℤ) : ℤ) : ℝ)|
          ≤ Real.exp A := by
      intro g _
      have hlt : P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H + 1 ≤ H := Nat.mod_lt _ hHPos
      have h' : ((P' g (e (f 1)) / H ^ (e (f 2) : ℕ) % H : ℕ) : ℝ) + 1 ≤ H := by
        exact_mod_cast hlt
      rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, Int.cast_natCast, Nat.abs_cast]
      linarith
    have hsum : |((C f : ℤ) : ℝ)| ≤ 2 ^ (dual_core_variant F) * Real.exp A := by
      simp only [C]; push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun g hg => by
        have := hTermBound g hg; push_cast at this; exact this)).trans ?_
      rw [Finset.card_powerset, nsmul_eq_mul]; push_cast
      have hc : (f 0).card ≤ (dual_core_variant F) := (Finset.card_le_univ _).trans (by simp)
      have : (2 : ℝ) ^ (f 0).card ≤ 2 ^ (dual_core_variant F) := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos A).le
    have h2 : (0 : ℝ) ≤ 2 ^ (dual_core_variant F) := by positivity
    calc |((C f : ℤ) : ℝ)| ≤ 2 ^ (dual_core_variant F) * Real.exp A := hsum
      _ ≤ 2 ^ (dual_core_variant F) * (Real.exp A + 2) := by nlinarith

theorem exists_bounded_residue_encoding : boundedResidueLiftStatement := bounded_residue_encoding_by_digits

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField NumberField.mixedEmbedding Module
open scoped nonZeroDivisors ComplexConjugate

section Dual
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))

private def rationalBasis : Basis (Fin (finrank ℚ F)) ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def traceDualBasis : Basis (Fin (finrank ℚ F)) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (rationalBasis ω)

private theorem rationalBasis_apply (j : Fin (finrank ℚ F)) : rationalBasis ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem trace_dual_mul_basis (k j : Fin (finrank ℚ F)) :
    Algebra.trace ℚ F (traceDualBasis ω k * rationalBasis ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem trace_dual_mul_eq_repr (k : Fin (finrank ℚ F)) (z : F) :
    Algebra.trace ℚ F (traceDualBasis ω k * z) = (rationalBasis ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (traceDualBasis ω k) = (rationalBasis ω).coord k := by
    refine (rationalBasis ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, trace_dual_mul_basis, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem trace_dual_mul_int_eq_repr (k : Fin (finrank ℚ F)) (a : 𝓞 F) :
    Algebra.trace ℚ F (traceDualBasis ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [trace_dual_mul_eq_repr]
  simp [rationalBasis]

private theorem eq_sum_trace_smul_dual (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * rationalBasis ω j) • traceDualBasis ω j := by
  conv_lhs => rw [← (traceDualBasis ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem sum_basis_mul_dual_eq_one : ∑ j, ((ω j : 𝓞 F) : F) * traceDualBasis ω j = 1 := by
  classical
  rw [(traceDualBasis ω).ext_elem_iff]
  intro i
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (rationalBasis ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← trace_dual_mul_eq_repr]
  simp only [rationalBasis_apply, traceDualBasis]
  congr 1
  ring

private theorem int_mul_dual_eq_sum_repr_mul_dual (x : 𝓞 F) (k : Fin (finrank ℚ F)) :
    (x : F) * traceDualBasis ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * traceDualBasis ω j := by
  conv_lhs => rw [eq_sum_trace_smul_dual ω ((x : F) * traceDualBasis ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * traceDualBasis ω k * rationalBasis ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← trace_dual_mul_int_eq_repr, rationalBasis_apply]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem traceDualBasis_mem_codifferent (k : Fin (finrank ℚ F)) :
    traceDualBasis ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := trace_dual_mul_int_eq_repr ω k a
  simpa using h.symm

private theorem different_mul_dual_is_integral (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F))
    (k : Fin (finrank ℚ F)) : ∃ z : 𝓞 F, (z : F) = (δ : F) * traceDualBasis ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (traceDualBasis_mem_codifferent ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

end Dual

section House
variable {F : Type} [Field F] [NumberField F]

private theorem trace_eq_sum_infinite_places (x : F) :
    ((Algebra.trace ℚ F x : ℚ) : ℝ) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (w.embedding x).re := by
  classical
  have h : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ x) (fun σ => σ x)
      fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h' : ((Algebra.trace ℚ F x : ℚ) : ℝ) = ∑ φ : F →+* ℂ, (φ x).re := by
    rw [← Complex.re_sum, ← h, Complex.ratCast_re]
  rw [h', ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (w.embedding x).re), Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h, ComplexEmbedding.conjugate_coe_eq]

private theorem house_le_of_nonneg_of_forall_place_le (y : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w y ≤ B) : house y ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private theorem house_le_twice_of_trace_bound (y : F) (S : ℝ) (hS : 0 ≤ S)
    (h : ∀ a : 𝓞 F, |((Algebra.trace ℚ F (y * a) : ℚ) : ℝ)| ≤ S * house (a : F)) :
    house y ≤ 2 * S := by
  classical
  obtain ⟨w₀, -, hw₀⟩ :=
    Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w y) Finset.univ_nonempty
  set g := w₀ y with hg
  have hg0 : 0 ≤ g := apply_nonneg _ _
  have hy : house y ≤ g := house_le_of_nonneg_of_forall_place_le y g hg0 fun w => hw₀ w (Finset.mem_univ _)
  rcases hg0.eq_or_lt with hGZeroEq | hgPos
  · linarith
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hOneLeD : 1 ≤ d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  set μ := idealApproximationConstant F with hμ
  have hμ0 : 0 < μ := by
    rw [hμ, idealApproximationConstant]; positivity
  set R : ℝ := 3 * d * μ with hR
  set e : ℂ := w₀.embedding y with he
  have hNormEmb : ‖e‖ = g := InfinitePlace.norm_embedding_eq w₀ y
  set t : InfinitePlace F → ℂ := fun w => if w = w₀ then ((R / g : ℝ) : ℂ) * conj e else 0
    with ht
  have hTBound : ∀ w, ‖t w‖ ≤ R := by
    intro w
    simp only [ht]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Complex.norm_conj, hNormEmb, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), div_mul_cancel₀ _ hgPos.ne']
    · rw [norm_zero]; positivity
  set x : mixedSpace F := (fun w => (t w.1).re, fun w => t w.1) with hx
  obtain ⟨u, hu, hUSpec⟩ := fractional_ideal_approximation F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
    (by simp) x
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  have hApprox : ∀ w : InfinitePlace F, ‖w.embedding (a : F) - t w‖ ≤ μ := by
    intro w
    have hc := hUSpec w
    rw [mul_one] at hc
    by_cases hw : w.IsReal
    · rw [normAtPlace_apply_of_isReal hw] at hc
      have hr : ∀ z : F, w.embedding z = ((InfinitePlace.embedding_of_isReal hw z : ℝ) : ℂ) :=
        fun z => (InfinitePlace.embedding_of_isReal_apply hw z).symm
      have hTReal : t w = (((t w).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [ht, Complex.ofReal_im]
          split_ifs with h0
          · subst h0
            rw [he, hr y, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im]
          · simp
      conv_lhs => rw [hr (a : F), hTReal]
      rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isReal] using hc
    · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [normAtPlace_apply_of_isComplex hw'] at hc
      rw [norm_sub_rev]
      simpa [hx, mixedEmbedding_apply_isComplex] using hc
  have ha : house ((a : 𝓞 F) : F) ≤ R + μ := by
    refine house_le_of_nonneg_of_forall_place_le _ _ (by positivity) fun w => ?_
    rw [← InfinitePlace.norm_embedding_eq]
    calc ‖w.embedding (a : F)‖ = ‖t w + (w.embedding (a : F) - t w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖t w‖ + ‖w.embedding (a : F) - t w‖ := norm_add_le _ _
      _ ≤ R + μ := add_le_add (hTBound w) (hApprox w)
  have hReEq : ∀ w, (w.embedding y * t w).re = if w = w₀ then R * g else 0 := by
    intro w
    simp only [ht]
    split_ifs with h0
    · rw [h0, ← he, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re, hNormEmb, pow_two, ← mul_assoc,
        div_mul_cancel₀ _ hgPos.ne']
    · simp
  have hReLower : ∀ w : InfinitePlace F,
      (w.embedding y * t w).re - g * μ ≤ (w.embedding (y * a)).re := by
    intro w
    have h1 : w.embedding (y * a) =
        w.embedding y * t w + w.embedding y * (w.embedding (a : F) - t w) := by
      rw [map_mul]; ring
    have h2 : ‖w.embedding y * (w.embedding (a : F) - t w)‖ ≤ g * μ := by
      rw [norm_mul, InfinitePlace.norm_embedding_eq]
      exact mul_le_mul (hw₀ w (Finset.mem_univ _)) (hApprox w) (norm_nonneg _) hg0
    have h3 := Complex.abs_re_le_norm (w.embedding y * (w.embedding (a : F) - t w))
    rw [h1, Complex.add_re]
    linarith [neg_abs_le (w.embedding y * (w.embedding (a : F) - t w)).re]
  have hTraceLower : R * g - d * (g * μ) ≤ ((Algebra.trace ℚ F (y * a) : ℚ) : ℝ) := by
    rw [trace_eq_sum_infinite_places]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * ((w.embedding y * t w).re - g * μ) =
        (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hReEq, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_mul, hd, ← InfinitePlace.sum_mult_eq]
      push_cast
      ring
    have hm : (1 : ℝ) ≤ w₀.mult := InfinitePlace.one_le_mult
    have hRGNonneg : 0 ≤ R * g := by positivity
    calc R * g - d * (g * μ) ≤ (w₀.mult : ℝ) * (R * g) - d * (g * μ) := by nlinarith
      _ = _ := hsum.symm
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hReLower w) (by positivity)
  have hAbsLe := (le_abs_self _).trans (h a)
  have hS' : S * house ((a : 𝓞 F) : F) ≤ S * (R + μ) := mul_le_mul_of_nonneg_left ha hS
  have key : 2 * d * μ * g ≤ 2 * d * μ * (2 * S) := by
    rw [hR] at hTraceLower hS'
    have h1 : S * μ * 1 ≤ S * μ * d := mul_le_mul_of_nonneg_left hOneLeD (mul_nonneg hS hμ0.le)
    linarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

end House

theorem exists_bounded_trace_dual_basis : boundedTraceDualBasisStatement := by
  intro F _ _ ω hω
  refine ⟨fun k => traceDualBasis ω k, fun j k => ?_, sum_basis_mul_dual_eq_one ω, int_mul_dual_eq_sum_repr_mul_dual ω, fun k => ?_,
    fun δ hδ k => different_mul_dual_is_integral ω δ hδ k⟩
  · rw [← rationalBasis_apply]
    exact trace_dual_mul_basis ω k j
  · refine house_le_twice_of_trace_bound _ _ (Real.exp_pos _).le fun a => ?_
    rw [trace_dual_mul_int_eq_repr]
    have h := hω.repr_le_house a k
    push_cast
    exact h

end ArithmeticCore.NumberFields

end
