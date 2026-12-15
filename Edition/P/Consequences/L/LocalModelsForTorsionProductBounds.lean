/- Reading edition
Constructs Weierstrass models adapted to the nonarchimedean size of j and transports
normalized torsion products through variable changes to combine local estimates.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma nonarchimedean_nat_cast_le_one2 (hWitness : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  hWitness.apply_natCast_le_one (by simp) (map_one v)

private lemma nonarchimedean_nat_mul_le (hWitness : IsNonarchimedean v) (n : ℕ) (x : K) : v (n * x) ≤ v x := by
  rw [map_mul]
  exact mul_le_of_le_one_left (v.nonneg x) (nonarchimedean_nat_cast_le_one2 hWitness n)

private lemma exists_variable_change_of_j_eq [IsAlgClosed K] {W W' : WeierstrassCurve K}
    (hΔ : W.Δ ≠ 0) (hDeltaAux : W'.Δ ≠ 0) (hj : jInv2 W = jInv2 W') :
    ∃ C : VariableChange K, C • W = W' := by
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  have : W'.IsElliptic := ⟨hDeltaAux.isUnit⟩
  refine exists_variableChange_of_j_eq W W' ?_
  rwa [j_eq, j_eq, inv_mul_eq_div, inv_mul_eq_div]

open Classical in
private lemma torsion_product_variable_change (hV : VariableChangeTorsionProductInvariant) (W : WeierstrassCurve K)
    (C : VariableChange K) {p : ℕ} (hp : p.Prime) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ T' : (C • W).toAffine.Point,
      addOrderOf T' = p ∧ normalizedTorsionProduct W p T = normalizedTorsionProduct (C • W) p T' := by
  obtain ⟨e, he⟩ := hV K W C
  have hT' : addOrderOf (e.symm T) = p := by rw [AddEquiv.addOrderOf_eq, hT]
  exact ⟨e.symm T, hT', by rw [← he p _ hp hT', e.apply_symm_apply]⟩

private lemma exists_bounded_model_of_integral_j [CharZero K] (hWitness : IsNonarchimedean v) {a b : K}
    (hab : a ^ 3 - b ^ 2 = 1728) (ha : v (a ^ 3) ≤ 1) :
    ∃ W : WeierstrassCurve K, W.Δ = 6 ^ 12 ∧ jInv2 W = a ^ 3 ∧ v W.b₂ ≤ 1 ∧ v W.b₄ ≤ 1 ∧
      v W.b₆ ≤ 1 ∧ v W.b₈ ≤ 1 := by
  have hA7 : v a ≤ 1 := by
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg a) three_ne_zero] at ha
  have hb1 : v b ≤ 1 := by
    have h1728 : v (-1728 : K) ≤ 1 := by
      rw [map_neg_eq_map]
      exact_mod_cast nonarchimedean_nat_cast_le_one2 hWitness 1728
    have hb : v (b ^ 2) ≤ 1 := by
      rw [show b ^ 2 = a ^ 3 + -1728 by linear_combination -hab]
      exact (hWitness _ _).trans (max_le ha h1728)
    rwa [map_pow, pow_le_one_iff_of_nonneg (v.nonneg b) two_ne_zero] at hb
  let W : WeierstrassCurve K := ⟨0, 0, 0, -27 * a, -54 * b⟩
  have hΔ : W.Δ = 6 ^ 12 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination 1259712 * hab
  refine ⟨W, hΔ, ?_, by simp [W, b₂], ?_, ?_, ?_⟩
  · rw [jInv2, hΔ]
    simp only [W, c₄, b₂, b₄]
    ring
  · rw [show W.b₄ = -(54 * a) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact (by exact_mod_cast nonarchimedean_nat_mul_le hWitness 54 a : v (54 * a) ≤ v a).trans hA7
  · rw [show W.b₆ = -(216 * b) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact (by exact_mod_cast nonarchimedean_nat_mul_le hWitness 216 b : v (216 * b) ≤ v b).trans hb1
  · rw [show W.b₈ = -(729 * a ^ 2) by simp only [W, b₈]; ring, map_neg_eq_map]
    have h : v ((729 : ℕ) * a ^ 2) ≤ v (a ^ 2) := nonarchimedean_nat_mul_le hWitness 729 _
    rw [Nat.cast_ofNat, map_pow] at h
    refine h.trans ?_
    exact pow_le_one₀ (v.nonneg a) hA7

private lemma exists_local_model_of_large_j (hWitness : IsNonarchimedean v) {j : K} (hj : 1 < v j) :
    ∃ W : WeierstrassCurve K, W.Δ ≠ 0 ∧ jInv2 W = j ∧ LocalBInvariantConditions v W ∧ v W.b₈ = (v j)⁻¹ := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero] at hj
    linarith
  have hvAux4 : v (j - 1728) = v j := by
    have h : v (-1728 : K) < v j := by
      rw [map_neg_eq_map]
      exact (by exact_mod_cast nonarchimedean_nat_cast_le_one2 hWitness 1728 : v (1728 : K) ≤ 1).trans_lt hj
    rw [sub_eq_add_neg]
    exact hWitness.add_eq_left_of_lt v.map_neg h
  have hdNonneg : j - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hvAux4
    linarith
  obtain ⟨τ, rfl⟩ : ∃ τ : K, τ⁻¹ + 1728 = j := ⟨(j - 1728)⁻¹, by rw [inv_inv, sub_add_cancel]⟩
  have hTauNonneg : τ ≠ 0 := by
    rintro rfl
    simp at hdNonneg
  have hvTauAux : v τ = (v (τ⁻¹ + 1728))⁻¹ := by rw [← hvAux4, add_sub_cancel_right, map_inv₀, inv_inv]
  have hVTauLt : v τ < 1 := by
    rw [hvTauAux]
    exact inv_lt_one_of_one_lt₀ hj
  have hVOnePlus : v (1 + 1296 * τ) = 1 := by
    have h : v (1296 * τ) < v 1 := by
      rw [map_one]
      exact (by exact_mod_cast nonarchimedean_nat_mul_le hWitness 1296 τ : v (1296 * τ) ≤ v τ).trans_lt hVTauLt
    exact (hWitness.add_eq_left_of_lt v.map_neg h).trans (map_one v)
  let W : WeierstrassCurve K := ⟨1, 0, 0, -36 * τ, -τ⟩
  have hbEight : W.b₈ = -τ * (1 + 1296 * τ) := by
    simp only [W, b₈]
    ring
  have hVB8 : v W.b₈ = v τ := by rw [hbEight, map_mul, map_neg_eq_map, hVOnePlus, mul_one]
  have hTauIdent : (τ⁻¹ + 1728) * τ = 1 + 1728 * τ := by rw [add_mul, inv_mul_cancel₀ hTauNonneg]
  have hΔ : W.Δ = (τ⁻¹ + 1728) ^ 2 * τ ^ 3 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    linear_combination (-τ * ((τ⁻¹ + 1728) * τ + 1 + 1728 * τ)) * hTauIdent
  have hc₄ : W.c₄ = (τ⁻¹ + 1728) * τ := by
    simp only [W, c₄, b₂, b₄]
    linear_combination -hTauIdent
  refine ⟨W, ?_, ?_, ⟨by simp [W, b₂], ?_, ?_, ?_, ?_⟩, hVB8.trans hvTauAux⟩
  · rw [hΔ]
    exact mul_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hTauNonneg)
  · rw [jInv2, hΔ, hc₄]
    field_simp
  · rw [hVB8, show W.b₄ = -(72 * τ) by simp only [W, b₄]; ring, map_neg_eq_map]
    exact_mod_cast nonarchimedean_nat_mul_le hWitness 72 τ
  · rw [hVB8, show W.b₆ = -(4 * τ) by simp only [W, b₆]; ring, map_neg_eq_map]
    exact_mod_cast nonarchimedean_nat_mul_le hWitness 4 τ
  · rwa [hVB8]
  · rw [hbEight]
    refine mul_ne_zero (neg_ne_zero.mpr hTauNonneg) fun h ↦ ?_
    rw [h, map_zero] at hVOnePlus
    exact zero_ne_one hVOnePlus

theorem torsion_product_bounds_of_local_models : LocalBoundsImplyClosedFieldBounds := by
  intro hV hN hI K _ _ _ v W hWitness hΔ p T hp hp3 hT
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq W.Δ (by norm_num : 0 < 12)
    have h4 : (u ^ 4) ^ 3 = W.Δ := by rw [← hu]; ring
    have h6 : (u ^ 6) ^ 2 = W.Δ := by rw [← hu]; ring
    have ha : (W.c₄ / u ^ 4) ^ 3 = jInv2 W := by rw [jInv2, div_pow, h4]
    have hab : (W.c₄ / u ^ 4) ^ 3 - (W.c₆ / u ^ 6) ^ 2 = 1728 := by
      rw [div_pow, div_pow, h4, h6, div_sub_div_same, ← W.c_relation, mul_div_cancel_right₀ _ hΔ]
    obtain ⟨W', hDeltaAux, hj', hb₂, hB4, hB6_2, hbEight⟩ := exists_bounded_model_of_integral_j hWitness hab (by rwa [ha])
    have hDiscPrimeNeZero : W'.Δ ≠ 0 := by
      rw [hDeltaAux]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨C, rfl⟩ := exists_variable_change_of_j_eq hΔ hDiscPrimeNeZero (hj'.trans ha).symm
    obtain ⟨T', hT', hR⟩ := torsion_product_variable_change hV W C hp T hT
    calc v 6 ^ (12 * (p - 1)) = v (C • W).Δ ^ (p - 1) := by rw [hDeltaAux, map_pow, ← pow_mul]
      _ ≤ v (normalizedTorsionProduct W p T) := hR ▸ hI K v (C • W) hWitness hDiscPrimeNeZero hb₂ hB4 hB6_2 hbEight p T' hp hp3 hT'
  · obtain ⟨W', hDeltaAux, hj', hN', hbEight⟩ := exists_local_model_of_large_j hWitness hj
    obtain ⟨C, rfl⟩ := exists_variable_change_of_j_eq hΔ hDeltaAux hj'.symm
    obtain ⟨T', hT', hR⟩ := torsion_product_variable_change hV W C hp T hT
    have hj0 : 0 < v (jInv2 W) ^ (p - 1) := pow_pos (by linarith) _
    rw [hR]
    rcases hN K v (C • W) hWitness hN' p T' hp hp3 hT' with h | h <;> rw [hbEight, inv_pow] at h
    · exact Or.inl (by simpa only [one_mul] using (le_mul_inv_iff₀ hj0).mp h)
    · exact Or.inr (by rw [h, inv_mul_cancel₀ hj0.ne'])

end ArithmeticResults
