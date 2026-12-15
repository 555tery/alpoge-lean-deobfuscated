/- Reading edition
Shows that pair sums occur among the comparison generators and derives an alternative
between an outgoing edge and a lower bound on the pair sum order.
-/

import P.Arithmetic.R.RadiusProductForTwoSmallCoordinates

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem pair_sum_mem_cone_generators (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ comparisonList D δ u := by
  unfold comparisonList
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem nu_corrected_difference_lt_radius [IsAlgClosed K] [CharZero K] (hS : RadiusProperties) {u : Fin 4 →
    F} (s : NondegenerateSolution D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : IsApproximateDerivation2 2 w δ) (fr : QuadraticCorrectionBounds w δ q)
        (N : LocalConfiguration D w u) (un : ∀ i, w (u i) = n746359 w u)
    (hX : pairingGrowth D w δ u < f670928 D w u ^ 14) :
    nu2 w u (hAConditions D δ q u / u 0 - u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) /
        u 2)) < pairingGrowth D w δ u := by
  have hyPolar := hS K F D u s w δ q h2 ap fr
  have hFirstBound4 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have hLeMul3 := un 2; have hLeU := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hURatio : w (u 3 / u 2) = 1 := by rw [map_div₀, hLeU.trans hLeMul3.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ pairingGrowth D w δ u →
      nu2 w u G < pairingGrowth D w δ u :=
    fun e hf hk => by
      rw [nu2, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 hyPolar.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have hNormLeR : ∀ G, nu2 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := nu_comp_perm_eq w u 1
  have hBetaPos := s.off 0 1 (by decide)
  have hEntry01 : w (u 0) = w (u 1) := valuation_eq_of_add_lt2 (by rw [add_comm]; exact N.2.1)
  have gamma_one_le_two_pow_I_one : w (u 1 / u 0) = 1 := by rw [map_div₀, hEntry01, div_self (pos v1).ne']
  have hbMem : (u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) + u 0 * logDeriv2 D (u 0 / u 1) / u 3 := by
    rw [log_deriv_div10 hBetaPos v3, log_deriv_div10 v1 v3, log_deriv_div10 v0 v1, map_add]; field_simp; ring
  have b1 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.sum_four_eq_zero
  have on : logDeriv2 D (-(u 1 / u 3)) = logDeriv2 D (u 1 / u 3) := by simp [logDeriv2, neg_div_neg_eq]
  have e : hAConditions D δ q u / u 0 - u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2) =
      ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
    simp only [hAConditions, neg_div, b1, on]
    rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, hbMem]
    generalize quadraticSymbol D δ q _ _ = f; generalize logDeriv2 D (u 1 / u 3) = x; generalize logDeriv2 D (u 0 / u 1) = y
    field_simp; ring
  have Z := hyPolar.2.2 N.1
  have key : ∀ y : F, nu2 w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < pairingGrowth D w δ u →
      w (u 1 * scaledPairSumHalfSymbol D δ u) ≤ w y →
      w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3)) ≤ w y → w (u 0 * logDeriv2 D (u 0 / u 1) / u 3) ≤ w y →
      nu2 w u (hAConditions D δ q u / u 0 - u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) /
          u 2)) < pairingGrowth D w δ u := fun y h a b c => by
    have := valuation_scaled_quadratic_symbol_neg_le (D := D) ap fr hFirstBound4 (div_ne_zero v1 v3)
        (div_ne_zero hBetaPos v3) (c := (u 0 + u 1) / u 3)
      (by convert a using 2; unfold scaledPairSumHalfSymbol; generalize halfSymbol D δ _ _ = j; field_simp) b (hbMem ▸ w.map_add_le b c)
    refine lt_of_le_of_lt ?_ h
    rw [e, hNormLeR, hNormLeR, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
  have hRatio02 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans hLeMul3.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < pairingGrowth D w δ u →
      nu2 w u G < pairingGrowth D w δ u := fun e hf hk => by rwa [nu2, e, map_mul, hf, one_mul]
  have importedHeightGapProof : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ pairingGrowth D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < pairingGrowth D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using hyPolar.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have k1_2 := key (u 1 * scaledPairSumHalfSymbol D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize scaledPairSumHalfSymbol D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, gamma_one_le_two_pow_I_one, hURatio, hRatio02, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u 3 ^ 3) = symbolOrMinorSize D w δ u := by
          rw [symbolOrMinorSize, if_pos N, map_mul, map_pow w (u 3), hLeU]
        have a : symbolOrMinorSize D w δ u ^ 14 ≤ pairingGrowth D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (pairMaxRatio w u * f670928 D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8 ≤ pairingGrowth D w δ u :=
            Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [pairMaxRatio, un 0, un 1, hLeMul3, hLeU, max_self, min_self, div_self (hLeU ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact importedHeightGapProof 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have k2 := key ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * weightedLogDerivSeventhPower D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, gamma_one_le_two_pow_I_one, hURatio, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [pairMaxRatio, un 0, un 1, hLeMul3, hLeU, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, hLeU, un 1, ← pp_eq_valuation_of_maximal_coord hLeU]
        have := pp_le_pair_max (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have hLower8 := key (u 0 * logDeriv2 D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := weightedLogDerivSeventhPower D u 0 1 3 * weightedLogDerivSeventhPower D u 0 1 3)
        (by rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, hURatio, hRatio02, one_pow, mul_one])
    (by have a : (f670928 D w u * o153732 D w u) ^ 7 ≤ pairingGrowth D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← pp_eq_valuation_of_maximal_coord hLeU, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (importedHeightGapProof 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (k1_2 a b); have c2 := fun a b => c (k2 a le_rfl b); have finiteness_branch_of_auxiliary_results :=
      fun a b => c (hLower8 a b le_rfl)
  generalize w (u 1 * scaledPairSumHalfSymbol D δ u) = x at c1 c2 finiteness_branch_of_auxiliary_results
  generalize w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3)) = y at c1 c2 finiteness_branch_of_auxiliary_results
  generalize w (u 0 * logDeriv2 D (u 0 / u 1) / u 3) = z at c1 c2 finiteness_branch_of_auxiliary_results
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => finiteness_branch_of_auxiliary_results (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => finiteness_branch_of_auxiliary_results b (a.trans b)

theorem exists_edge_or_pair_sum_order_ge {u : Fin 4 → F} (s : NondegenerateSolution D u) {B : Set F} (hB : base_proof u ⊆ B)
    (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (sub : ∀ δ q,
        pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (secondaryOrder ((C.S e.1).w e.2 (u i))) (secondaryOrder ((C.S e.1).w e.2 (u j))) ≤ secondaryOrder
          ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, curveParamPoint, -, -, -, h3⟩)
  · simp [boundary_order_zero f (hB (.inl ⟨i, rfl⟩)), boundary_order_zero f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (mem_bounded_products_of_mem4 (by norm_num) ha))).1
    rw [m _ (coord_mem_comparison_list D _ u i), m _ (coord_mem_comparison_list D _ u j), m _ (pair_sum_mem_cone_generators _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → secondaryOrder (v (u k)) ≤ secondaryOrder (v (u i + u j)) := fun k c =>
      (((le_iff_dim_lt_or_eq_and_order_ge2 (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [curveParamPoint.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end ArithmeticCore.DiophantineExamples
