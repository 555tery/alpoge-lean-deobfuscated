/- Reading edition
Combines determinant estimates at infinite and finite places with the product formula to
bound products of successive minima and selected frame determinants.
-/

module
public import P.Roth.S.SuccessiveArchimedeanHeightMinima

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem abs_det_le_factorial_mul_row_col_products {A : Type*} [CommRing A] [Nontrivial A] (abv : AbsoluteValue A ℝ)
    (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ j, 0 ≤ l j)
    (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem finite_place_sum_le_of_forall_le3 (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf

private theorem finite_place_det_le_prod_row_bounds (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine finite_place_sum_le_of_forall_le3 v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c

theorem finprod_le_prod_of_le_one {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

private theorem finite_place_le_one_of_is_integral9 (v : FinitePlace K) {α : K} (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem one_lt_residue_field_size2 (v : FinitePlace K) : 1 < placeNorm2 v := by
  unfold placeNorm2
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

theorem is_integral_det_of_entries (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hMEqMapMatrix : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [hMEqMapMatrix, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

private theorem one_le_prod_infinite_places_of_is_integral {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have hNormNeZero : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at hNormNeZero
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    exact hNormNeZero (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hZNeZero
  simp only [eq_intCast]
  exact_mod_cast h1

private theorem one_le_pow_mul_infinite_place_pow {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := one_le_prod_infinite_places_of_is_integral hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _

private theorem finprod_finite_places_eq_inv_prod_infinite {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl

private theorem one_le_pow_mul_prod_finite_places {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := finprod_le_prod_of_le_one (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => finite_place_le_one_of_is_integral9 v hα) S
  rw [finprod_finite_places_eq_inv_prod_infinite h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (one_le_prod_infinite_places_of_is_integral hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)

theorem weighted_archimedean_sup_nonneg (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ weightedArchimedeanSup A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)

private theorem mul_vec_le_exp_mul_weighted_archimedean_sup (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * weightedArchimedeanSup A b z := by
  have h := mul_le_mul_of_nonneg_left (weighted_coordinate_le_archimedean_sup A b z w i) (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem det_prod_le_of_successive_minima_family (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : successiveMinima A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, placeNorm2 v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have hXIsUnit : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp hXIsUnit).ne_zero
  have hDetIntegral : IsIntegral ℤ X.det := is_integral_det_of_entries X fun i j => (hk j).1.1 i
  have hLamNonneg : ∀ j, 0 ≤ lam j := fun j => by rw [(hk j).2.1]; exact weighted_archimedean_sup_nonneg _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := abs_det_le_factorial_mul_row_col_products w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) hLamNonneg fun i j => by
        rw [hmul, (hk j).2.1]
        exact mul_vec_le_exp_mul_weighted_archimedean_sup A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (placeNorm2 v ^ a v i)⁻¹ := by
    intro v hWitness
    rw [← map_mul, ← det_mul]
    refine finite_place_det_le_prod_row_bounds v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v hWitness i
    rwa [_root_.zpow_neg, zpow_natCast] at h
  set detInfProd := ∏ w : InfinitePlace K, w X.det ^ w.mult with hPDelta
  set detFinProd := ∏ v ∈ A.T, v X.det with hDetFinProd
  set PT := ∏ v ∈ A.T, v (A.fin v).det with hPLe
  set NT := ∏ v ∈ A.T, ∏ i, placeNorm2 v ^ a v i with hTBound
  have hDetInfProdPos : 0 < detInfProd := lt_of_lt_of_le one_pos (one_le_prod_infinite_places_of_is_integral hDetIntegral hδ)
  have hF : detInfProd⁻¹ ≤ detFinProd := by
    have h := finprod_le_prod_of_le_one (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => finite_place_le_one_of_is_integral9 v hDetIntegral) A.T
    rwa [finprod_finite_places_eq_inv_prod_infinite hδ] at h
  have hNTPos : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (one_lt_residue_field_size2 v)) _
  have hPTNonneg : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have hPTMulDetFinLeInv : PT * detFinProd ≤ NT⁻¹ := by
    rw [hPLe, hDetFinProd, ← prod_mul_distrib, hTBound, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v hWitness => ?_
    rw [← prod_inv_distrib]
    exact hfin v hWitness
  have hPTMulNTLeDetInf : PT * NT ≤ detInfProd := by
    have h1 : PT * NT * detInfProd⁻¹ ≤ 1 := by
      calc PT * NT * detInfProd⁻¹ ≤ PT * NT * detFinProd :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg hPTNonneg hNTPos.le)
        _ = (PT * detFinProd) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right hPTMulDetFinLeInv hNTPos.le
        _ = 1 := inv_mul_cancel₀ hNTPos.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 hDetInfProdPos.le
    rwa [mul_assoc, inv_mul_cancel₀ hDetInfProdPos.ne', mul_one, one_mul] at h2
  have hInfDetProductBound : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * detInfProd ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [hPDelta, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have hWeightedProductEq : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * detInfProd :=
        mul_le_mul_of_nonneg_left hPTMulNTLeDetInf (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := hInfDetProductBound
    _ = _ := hWeightedProductEq

private theorem infinite_place_selected_forms_det_le {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : IntegralEntryBound L h₁)
    (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h

theorem one_le_mul_selected_forms_det_prod {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) (hL : IntegralEntryBound L h₁)
    (hh : 0 ≤ h₁) (T : Finset (FinitePlace K)) (archIndex : InfinitePlace K → Fin n → Fin R)
    (finiteIndex3 : FinitePlace K → Fin n → Fin R) (hF : PlacewiseLinearIndependent L T archIndex finiteIndex3) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have hOneLeH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have hIndexInImageSpec : ∀ J : Fin n → Fin R, ((∃ w : InfinitePlace K, archIndex w = J) ∨ ∃ v ∈ T, finiteIndex3 v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, hWitness, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (archIndex w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (finiteIndex3 v i) j)).mp (hF.2 v hWitness))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => is_integral_det_of_entries _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult :=
      fun w => one_le_pow_mul_infinite_place_pow (hint (archIndex w)) (hIndexInImageSpec _ (Or.inl ⟨w, rfl⟩)) hOneLeH
        (fun w' => infinite_place_selected_forms_det_le hL (archIndex w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult := by
      exact one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) * ∏ v ∈ T, v ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have hFinDetProductEq : ∏ v ∈ T, v ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).fin v).det =
        ∏ J ∈ T.image finiteIndex3, ∏ v ∈ T with finiteIndex3 v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := finiteIndex3) (t := T.image finiteIndex3)
        (fun v hWitness => mem_image_of_mem finiteIndex3 hWitness)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v hWitness => ?_
      show v (Matrix.of fun i j => L (finiteIndex3 v i) j).det = v (α J)
      rw [(mem_filter.1 hWitness).2]
    have hIndexJ : ∀ J ∈ T.image finiteIndex3, 1 ≤ H ^ d * ∏ v ∈ T with finiteIndex3 v = J, v (α J) := by
      intro J hIndexJ
      obtain ⟨v, hWitness, rfl⟩ := mem_image.1 hIndexJ
      exact one_le_pow_mul_prod_finite_places (hint (finiteIndex3 v)) (hIndexInImageSpec _ (Or.inr ⟨v, hWitness, rfl⟩)) hOneLeH
        (fun w => infinite_place_selected_forms_det_le hL (finiteIndex3 v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image finiteIndex3, H ^ d * ∏ v ∈ T with finiteIndex3 v = J, v (α J) := by
      exact one_le_prod₀ hIndexJ
    have hImageCardLe : (T.image finiteIndex3).card ≤ R ^ n := by
      calc (T.image finiteIndex3).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fun, Fintype.card_fin]
    rw [hFinDetProductEq]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image finiteIndex3, H ^ d * ∏ v ∈ T with finiteIndex3 v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image finiteIndex3).card *
          ∏ J ∈ T.image finiteIndex3, ∏ v ∈ T with finiteIndex3 v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image finiteIndex3, ∏ v ∈ T with finiteIndex3 v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ hOneLeH (Nat.mul_le_mul_left _ hImageCardLe)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((LocalFormMatrices.ofPlacewiseRows L T archIndex finiteIndex3).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring

end ArithmeticCore.Roth2.Subspace2
