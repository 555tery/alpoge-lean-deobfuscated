/- Reading edition
Uses logarithmic derivatives and uniformizer factorizations to bound logarithmic
determinant valuations by ordinary determinant valuations on integral tuples.
-/

import P.Arithmetic.D.DiscreteValuationJacobianComparison

noncomputable section

namespace ArithmeticCore.DoubleExpInput

section MinpolyCoeffs

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem log_deriv_mul (δ : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_inv (δ : Derivation ℚ K K) {x : K} (hx : x ≠ 0) : δ x⁻¹ / x⁻¹ = -(δ x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem log_deriv_zpow2 (δ : Derivation ℚ K K) {y : K} (hy : y ≠ 0) (a : ℤ) :
    δ (y ^ a) / y ^ a = a * (δ y / y) := by
  refine Int.induction_on a (by simp) (fun k ih => ?_) fun k ih => ?_
  · rw [zpow_add_one₀ hy, log_deriv_mul δ (zpow_ne_zero _ hy) hy, ih]
    push_cast
    ring
  · rw [zpow_sub_one₀ hy, log_deriv_mul δ (zpow_ne_zero _ hy) (inv_ne_zero hy), ih, log_deriv_inv δ hy]
    push_cast
    ring

variable (O : ValuationSubring K)

omit [CharZero K] in
theorem coe_unit_inv_eq_inv_coe (e : Oˣ) : (((e⁻¹ : Oˣ) : O) : K) = ((e : O) : K)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one])

omit [CharZero K] in
theorem exists_zpow_uniformizer_mul_unit [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    ∃ (a : ℤ) (e : Oˣ), x = (π : K) ^ a * ((e : O) : K) := by
  rcases O.mem_or_inv_mem x with h | h
  · have h0 : (⟨x, h⟩ : O) ≠ 0 := fun h0 => hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    exact ⟨k, e, by rw [hx', zpow_natCast, mul_comm]⟩
  · have h0 : (⟨x⁻¹, h⟩ : O) ≠ 0 := fun h0 => inv_ne_zero hx (congrArg Subtype.val h0)
    obtain ⟨k, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ
    have hx' : x⁻¹ = ((e : O) : K) * (π : K) ^ k := by simpa using congrArg Subtype.val he
    refine ⟨-k, e⁻¹, ?_⟩
    rw [← inv_inv x, hx', mul_inv, zpow_neg, zpow_natCast, coe_unit_inv_eq_inv_coe, mul_comm]

omit [CharZero K] in
theorem det_eq_zero_of_proportional_rows {M : Matrix (Fin n) (Fin n) K} {l₁ l₂ : Fin n} (h12 : l₁ ≠ l₂)
    {p : Fin n → K} {c₁ c₂ : K} (h1 : M l₁ = c₁ • p) (h2 : M l₂ = c₂ • p) : M.det = 0 := by
  by_cases hc : c₁ = 0
  · exact Matrix.det_eq_zero_of_row_eq_zero l₁ fun j => by simp [h1, hc]
  · rw [← Matrix.det_updateRow_add_smul_self M h12.symm (-(c₂ / c₁))]
    refine Matrix.det_eq_zero_of_row_eq_zero l₂ fun j => ?_
    simp only [Matrix.updateRow_self, h1, h2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

variable (D : Fin n → Derivation ℚ K K)

theorem valuation_volume_eq_of_units {u : Fin n → K} (hu : ∀ l, O.valuation (u l) = 1) :
    O.valuation (volume3 D u) = O.valuation (base_scale_input D u) := by
  rw [log_det_eq_det_mul_prod_inv, map_mul, map_inv₀, map_prod, Finset.prod_eq_one fun l _ => hu l, inv_one, mul_one]

theorem exists_integral_tuple_volume_bound [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {u : Fin n → K}
    (hu : ∀ l, u l ≠ 0) :
    ∃ w : Fin n → K, (∀ l, w l ∈ O) ∧ O.valuation (π : K) * O.valuation (volume3 D u) ≤ O.valuation (base_scale_input D w) := by
  classical
  have hPiNeZero : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  choose a e he using fun l => exists_zpow_uniformizer_mul_unit O hπ (hu l)
  let ε : Fin n → K := fun l => ((e l : O) : K)
  have hε0 : ∀ l, ε l ≠ 0 := fun l h => (e l).ne_zero (Subtype.ext h)
  have hUnitVal : ∀ l, O.valuation (ε l) = 1 := fun l => O.valuation_unit (e l)
  let r : Fin n → Fin n → K := fun l j => D j (ε l) / ε l
  let p : Fin n → K := fun j => D j (π : K) / π
  let c : Fin n → K := fun l => (a l : K)
  have hrows : (fun i j => D j (u i) / u i : Fin n → Fin n → K) = r + fun l => c l • p := by
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he i, log_deriv_mul (D j) (zpow_ne_zero _ hPiNeZero) (hε0 i), log_deriv_zpow2 (D j) hPiNeZero]
    simp only [r, p, c]
    ring
  let w : Finset (Fin n) → Fin n → K := fun s l => if l ∈ s then ε l else π
  have hw : ∀ s l, w s l ∈ O := by
    intro s l
    by_cases h : l ∈ s
    · simp [w, h, ε]
    · simp [w, h]
  have hDetPiecewise : ∀ s, volume3 D (w s) = Matrix.det (Matrix.of (s.piecewise r fun _ => p)) := by
    intro s
    have h : (fun i j => D j (w s i) / w s i : Fin n → Fin n → K) = s.piecewise r fun _ => p := by
      funext i j
      by_cases h : i ∈ s
      · simp [w, h, r, Finset.piecewise]
      · simp [w, h, p, Finset.piecewise]
    exact congrArg (fun f => Matrix.det (Matrix.of f)) h
  have hPointwise : ∀ s : Finset (Fin n), O.valuation (π : K) *
      O.valuation (Matrix.det (Matrix.of (s.piecewise r fun l => c l • p))) ≤ O.valuation (base_scale_input D (w s)) := by
    intro s
    by_cases h2 : ∃ l₁ l₂, l₁ ≠ l₂ ∧ l₁ ∉ s ∧ l₂ ∉ s
    · obtain ⟨l₁, l₂, h12, h1, h2'⟩ := h2
      have hr1 : Matrix.of (s.piecewise r fun l => c l • p) l₁ = c l₁ • p := by
        funext j
        simp [Finset.piecewise, h1]
      have hR5 : Matrix.of (s.piecewise r fun l => c l • p) l₂ = c l₂ • p := by
        funext j
        simp [Finset.piecewise, h2']
      rw [det_eq_zero_of_proportional_rows h12 hr1 hR5, map_zero, mul_zero]
      exact zero_le
    · push Not at h2
      by_cases hs : ∀ l, l ∈ s
      · have hM : Matrix.of (s.piecewise r fun l => c l • p) = Matrix.of fun l j => D j (ε l) / ε l := by
          ext l j
          simp [Finset.piecewise, hs l, r]
        have hws : w s = ε := by
          funext l
          simp [w, hs l]
        rw [hM, hws]
        change O.valuation (π : K) * O.valuation (volume3 D ε) ≤ _
        rw [valuation_volume_eq_of_units O D hUnitVal]
        exact mul_le_of_le_one_left' (O.valuation_le_one π)
      · push Not at hs
        obtain ⟨l₀, hl₀⟩ := hs
        have hBounds2 : ∀ l, l ≠ l₀ → l ∈ s := fun l hl => h2 l₀ l (Ne.symm hl) hl₀
        have hM : Matrix.of (s.piecewise r fun l => c l • p) =
            (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ (c l₀ • p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Finset.piecewise, hBounds2 l hl, Matrix.updateRow_ne hl]
        have hN : (Matrix.of (s.piecewise r fun _ => p)).updateRow l₀ p =
            Matrix.of (s.piecewise r fun _ => p) := by
          ext l j
          by_cases hl : l = l₀
          · subst hl
            simp [Finset.piecewise, hl₀]
          · simp [Matrix.updateRow_ne hl]
        rw [hM, Matrix.det_updateRow_smul, hN, ← hDetPiecewise s, log_det_eq_det_mul_prod_inv]
        have hProdBound : ∏ l, w s l = (π : K) * ∏ l ∈ Finset.univ.erase l₀, ε l := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
          congr 1
          · simp [w, hl₀]
          · exact Finset.prod_congr rfl fun l hl => by simp [w, hBounds2 l (Finset.ne_of_mem_erase hl)]
        have hv1 : O.valuation (∏ l ∈ Finset.univ.erase l₀, ε l) = 1 := by
          rw [map_prod]
          exact Finset.prod_eq_one fun l _ => hUnitVal l
        have hc : O.valuation (c l₀) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O (a l₀))
        have hUniformizerVal : O.valuation (π : K) ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNeZero
        rw [hProdBound, map_mul, map_mul, map_inv₀, map_mul, hv1, mul_one, mul_left_comm,
          mul_left_comm (O.valuation (π : K)), mul_inv_cancel₀ hUniformizerVal, mul_one]
        exact mul_le_of_le_one_left' hc
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s => O.valuation (base_scale_input D (w s)))
    Finset.univ_nonempty
  refine ⟨w s₀, hw s₀, ?_⟩
  have hsum : volume3 D u = ∑ s : Finset (Fin n), Matrix.det (Matrix.of (s.piecewise r fun l => c l • p)) := by
    rw [volume3, show (Matrix.of fun i j => D j (u i) / u i) = Matrix.of (r + fun l => c l • p) from
      congrArg Matrix.of hrows]
    exact Matrix.detRowAlternating.map_add_univ r _
  rw [← map_mul, hsum, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun s _ => ?_
  rw [map_mul]
  exact (hPointwise s).trans (hs₀ s (Finset.mem_univ s))

end MinpolyCoeffs

end ArithmeticCore.DoubleExpInput
