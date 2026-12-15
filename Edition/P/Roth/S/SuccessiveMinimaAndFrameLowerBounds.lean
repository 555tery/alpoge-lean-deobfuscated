/- Reading edition
Establishes monotonicity of successive minima and uses determinant and house estimates to
bound the weighted size of nonzero integral vectors under independent linear forms.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem successiveMinima.monotone3 {A : LocalFormMatrices K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (h : successiveMinima A a b x lam) : Monotone lam := by
  intro i j hij
  obtain ⟨hli, hx⟩ := h
  rw [(hx j).2.1]
  refine (hx i).2.2 (x j) (hx j).1 fun hmem => ?_
  have hj : j ∉ {l : Fin n | l.val < i.val} := fun hl =>
    absurd hl (not_lt.mpr (Fin.le_iff_val_le_val.mp hij))
  exact hli.notMem_span_image hj hmem

theorem weighted_coordinate_le_archimedean_sup2 (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) : Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedArchimedeanSup A b z := by
  unfold weightedArchimedeanSup
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove w)
  exact le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    (Set.finite_range _).bddAbove i

theorem is_integral_det {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin m) (Fin m) (𝓞 K) := fun i j => ⟨M i j, h i j⟩
  have hM : M = (algebraMap (𝓞 K) K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

theorem house_det_le3 {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (E : ℝ) (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := Matrix.det_le (abv := NumberField.place φ) (x := E) (A := M) fun i j => by
    rw [NumberField.place_apply]
    exact (norm_embedding_le_house _ φ).trans (hE i j)
  rw [NumberField.place_apply] at h
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

theorem inv_house_bound_pow_le_infinite_place {δ : K} (hδ : IsIntegral ℤ δ) (hDeltaNeZero5 : δ ≠ 0) {H : ℝ} (hOneLeH : 1 ≤ H)
    (hH : house δ ≤ H) (w : InfinitePlace K) : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ := by
  classical
  let α : 𝓞 K := ⟨δ, hδ⟩
  have hα : α ≠ 0 := fun h => hDeltaNeZero5 (congrArg (fun y : 𝓞 K => (y : K)) h)
  have hN : (1 : ℝ) ≤ ∏ w' : InfinitePlace K, w' δ ^ w'.mult := by
    have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ ((α : 𝓞 K) : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast h1
  have hle : ∀ w' : InfinitePlace K, w' δ ≤ H := fun w' => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_embedding_le_house δ _).trans hH
  have hProdLe : ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, H ^ w'.mult :=
          Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (apply_nonneg _ _) _)
            fun w' _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w') _
      _ = H ^ ∑ w' ∈ Finset.univ.erase w, w'.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ Module.finrank ℚ K := by
          refine pow_le_pow_right₀ hOneLeH ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hN
  have hPowPos : 0 < H ^ Module.finrank ℚ K := pow_pos (by linarith) _
  have hInvLe : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ ^ w.mult := by
    rw [inv_le_iff_one_le_mul₀ hPowPos]
    calc (1 : ℝ) ≤ _ := hN
      _ ≤ w δ ^ w.mult * H ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left hProdLe (pow_nonneg (apply_nonneg _ _) _)
  rcases le_or_gt 1 (w δ) with h1 | h1
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeH)) h1
  · exact hInvLe.trans (pow_le_of_le_one (apply_nonneg _ _) h1.le (InfinitePlace.mult_ne_zero))

theorem det_compound_matrix_ne_zero (hCB : CompoundMatrixIdentities) (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : M.det ≠ 0) : (exteriorPowerMatrix s M).det ≠ 0 := by
  have h := (hCB K n s M M⁻¹).1
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), (hCB K n s M M⁻¹).2.1] at h
  exact det_ne_zero_of_right_inverse h.symm

theorem det_ne_zero_of_linear_independent_rows {M : Matrix (Fin n) (Fin n) K} (h : LinearIndependent K fun i => M i) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

theorem weighted_archimedean_sup_lower_bound (hDAux6 : DeterminantMinProductBound) {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IntegralEntryBound L h₁) (hh₁ : 0 ≤ h₁) (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
    (finiteIndex3 : FinitePlace K → Fin n → Fin R) (hInfiniteRowsIndependent : ∀ w, LinearIndependent K fun i => L (archIndex w i))
    (b : InfinitePlace K → Fin n → ℝ) (β : ℝ) (hb : ∀ w i, b w i ≤ β) (z : Fin n → K)
    (hz : ∀ j, IsIntegral ℤ (z j)) (hzNeZero : z ≠ 0) :
    Real.exp (-β) * (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (Module.finrank ℚ K + 1))⁻¹ ≤
      weightedArchimedeanSup (LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3) b z := by
  classical
  set A := LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3
  set m := weightedArchimedeanSup A b z
  set H : ℝ := (n.factorial : ℝ) * Real.exp (n * h₁)
  have hOneLeExp : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  have hOneLeH : 1 ≤ H := by
    have : 1 ≤ Real.exp (n * h₁) := Real.one_le_exp (by positivity)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact one_le_mul_of_one_le_of_one_le hf this
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hzNeZero (funext hc)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨z j, hz j⟩)
    (fun h => hj (congrArg (fun y : 𝓞 K => (y : K)) h))
  set w := InfinitePlace.mk σ
  have hwz : 1 ≤ w (z j) := by
    rw [InfinitePlace.apply]
    exact hσ
  set M := A.inf w
  have hLinIndep : LinearIndependent K fun i => M i := hInfiniteRowsIndependent w
  have hDetNe : M.det ≠ 0 := det_ne_zero_of_linear_independent_rows hLinIndep
  have hIntegral : ∀ r c, IsIntegral ℤ (M r c) := fun r c => (hL _ _).1
  have hLeHouse : ∀ y : K, w y ≤ house y := fun y => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house y _
  have hEntryBound : ∀ r c, house (M r c) ≤ Real.exp h₁ := fun r c => (hL _ _).2
  have hDetHouse : house M.det ≤ H := by
    calc house M.det ≤ _ := house_det_le3 M _ hEntryBound
      _ = H := by simp only [H, Real.exp_nat_mul]
  have hAux := inv_house_bound_pow_le_infinite_place (is_integral_det M hIntegral) hDetNe hOneLeH hDetHouse w
  have hm0 : 0 ≤ m :=
    le_trans (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (weighted_coordinate_le_archimedean_sup2 A b z w j)
  have hRowBound : ∀ r, w ((M *ᵥ z) r) ≤ Real.exp β * m := fun r => by
    have h1 := weighted_coordinate_le_archimedean_sup2 A b z w r
    have h2 : w ((M *ᵥ z) r) ≤ Real.exp (b w r) * m := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb w r)) hm0)
  have hCramer : M.det * z j = (M.updateCol j (M *ᵥ z)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
  set C := max (Real.exp h₁) (Real.exp β * m)
  set quarterMin : Fin n → ℝ := fun c => if c = j then Real.exp β * m else Real.exp h₁
  have hQuarterNonneg : ∀ c, 0 ≤ quarterMin c := fun c => by
    simp only [quarterMin]
    split_ifs <;> positivity
  have hQuarterLe : ∀ c, quarterMin c ≤ C := fun c => by
    simp only [quarterMin]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hD := hDAux6 K w.1 n (M.updateCol j (M *ᵥ z)) (fun _ => 1) (fun _ => C) quarterMin 1 zero_le_one
    (fun _ => zero_le_one) (fun _ => le_trans (hQuarterNonneg j) (hQuarterLe j)) hQuarterNonneg (fun r c => by
      rw [one_mul, one_mul, min_eq_right (hQuarterLe c), updateCol_apply]
      simp only [quarterMin]
      split_ifs with hc
      · exact hRowBound r
      · exact (hLeHouse _).trans (hEntryBound r c))
  have hProdQuarter : ∏ c, quarterMin c ≤ Real.exp β * m * Real.exp h₁ ^ n := by
    rw [Fintype.prod_eq_mul_prod_compl j quarterMin]
    have : ∏ c ∈ ({j}ᶜ : Finset (Fin n)), quarterMin c ≤ Real.exp h₁ ^ n := by
      calc ∏ c ∈ ({j}ᶜ : Finset (Fin n)), quarterMin c
          = ∏ c ∈ ({j}ᶜ : Finset (Fin n)), Real.exp h₁ := Finset.prod_congr rfl fun c hc => by
            simp only [quarterMin, if_neg (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr)]
        _ = Real.exp h₁ ^ ({j}ᶜ : Finset (Fin n)).card := Finset.prod_const _
        _ ≤ Real.exp h₁ ^ n := by
          refine pow_le_pow_right₀ hOneLeExp ?_
          simpa using Finset.card_le_univ ({j}ᶜ : Finset (Fin n))
    simp only [quarterMin, if_pos rfl]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have key : (H ^ Module.finrank ℚ K)⁻¹ ≤ H * Real.exp β * m := by
    calc (H ^ Module.finrank ℚ K)⁻¹ ≤ w M.det := hAux
      _ ≤ w M.det * w (z j) := le_mul_of_one_le_right (apply_nonneg _ _) hwz
      _ = w.1 (M.updateCol j (M *ᵥ z)).det := by rw [← hCramer, map_mul]; rfl
      _ ≤ (n.factorial : ℝ) * 1 ^ n * (∏ _i : Fin n, (1 : ℝ)) *
            min (∏ _i : Fin n, C) (∏ c, quarterMin c) := hD
      _ ≤ (n.factorial : ℝ) * (Real.exp β * m * Real.exp h₁ ^ n) := by
          simp only [one_pow, mul_one, Finset.prod_const_one]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hProdQuarter) (by positivity)
      _ = H * Real.exp β * m := by
          simp only [H, Real.exp_nat_mul]
          ring
  have hHPos : 0 < H := by linarith
  calc Real.exp (-β) * (H ^ (Module.finrank ℚ K + 1))⁻¹
      = (H ^ Module.finrank ℚ K)⁻¹ * (Real.exp (-β) * H⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
    _ ≤ (H * Real.exp β * m) * (Real.exp (-β) * H⁻¹) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = m := by
        rw [Real.exp_neg]
        field_simp

end ArithmeticCore.Roth2.Subspace2
