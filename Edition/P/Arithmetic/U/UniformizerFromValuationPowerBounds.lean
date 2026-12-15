/- Reading edition
Bounds valuation powers in finite extensions to construct a generator of the maximal ideal
that together with the given residue parameter forms a transcendence basis.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace UniformizerWithAlgebraicGenerationExists

variable {K : Type} [Field K] [CharZero K] {O : ValuationSubring K} {z π : K}

theorem transcendental_of_gridBoundary (hz : HasTranscendentalResidue2 O z) : Transcendental ℚ z := by
  rintro ⟨p, hp, h⟩
  have h1 := hz p hp
  rw [h, map_zero] at h1
  exact zero_ne_one h1

omit [CharZero K] in
theorem valuation_eval_eq_pow_nat_trailing_degree {f : K[X]} (hf : f ≠ 0)
    (hc : ∀ i ∈ f.support, O.valuation (f.coeff i) = 1) (hPiNeZero : π ≠ 0)
    (hπ : O.valuation π < 1) :
    O.valuation (f.eval π) = O.valuation π ^ f.natTrailingDegree := by
  classical
  have hj := natTrailingDegree_mem_support_of_nonzero hf
  rw [eval_eq_sum, sum_def, Valuation.map_sum_eq_of_lt _ hj]
  · rw [map_mul, hc _ hj, one_mul, map_pow]
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    rw [map_mul, map_mul, hc _ hi.1, hc _ hj, one_mul, one_mul, map_pow, map_pow]
    have hlt : f.natTrailingDegree < i :=
      lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp _ hi.1) (Ne.symm hi.2)
    exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPiNeZero)) hπ hlt

theorem valuation_eq_one_of_mem_adjoin (hz : HasTranscendentalResidue2 O z) {c : K} (hc : c ∈ Algebra.adjoin ℚ {z})
    (hc0 : c ≠ 0) : O.valuation c = 1 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hc
  exact hz p (by rintro rfl; exact hc0 (map_zero _))

theorem valuation_aeval_eq_pow6 (hz : HasTranscendentalResidue2 O z) (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    {f : (Algebra.adjoin ℚ {z})[X]} (hf : f ≠ 0) :
    ∃ t : ℕ, O.valuation (aeval π f) = O.valuation π ^ t := by
  refine ⟨(f.map (algebraMap _ K)).natTrailingDegree, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  refine valuation_eval_eq_pow_nat_trailing_degree ?_ (fun i hi => ?_) hPiNeZero hπ
  · exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hf
  · rw [mem_support_iff, coeff_map] at hi
    rw [coeff_map]
    exact valuation_eq_one_of_mem_adjoin hz (f.coeff i).2 hi

theorem transcendental_over_adjoin_of_lt_one (hz : HasTranscendentalResidue2 O z) (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1) :
    Transcendental (Algebra.adjoin ℚ {z}) π := by
  rintro ⟨f, hf, h⟩
  obtain ⟨t, ht⟩ := valuation_aeval_eq_pow6 hz hPiNeZero hπ hf
  rw [h, map_zero] at ht
  exact pow_ne_zero t ((Valuation.ne_zero_iff _).2 hPiNeZero) ht.symm

theorem algebraicIndependent_pi_z (hz : HasTranscendentalResidue2 O z) (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1) :
    AlgebraicIndependent ℚ ![π, z] := by
  have h1 : AlgebraicIndependent ℚ (fun _ : Fin 1 => z) :=
    algebraicIndependent_unique_type_iff.2 (transcendental_of_gridBoundary hz)
  have h2 : AlgebraicIndependent ℚ (fun o : Option (Fin 1) => o.elim π fun _ => z) :=
    (h1.option_iff_transcendental π).2 (by
      rw [Set.range_const]; exact transcendental_over_adjoin_of_lt_one hz hPiNeZero hπ)
  convert h2.comp _ (finSuccEquiv 1).injective using 1
  funext i
  fin_cases i <;> rfl

theorem valuation_mem_adjoin_pair_eq_pow (hz : HasTranscendentalResidue2 O z) (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    {r : K} (hr : r ∈ Algebra.adjoin ℚ {π, z}) (hr0 : r ≠ 0) :
    ∃ t : ℕ, O.valuation r = O.valuation π ^ t := by
  rw [← Set.union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin,
    Subalgebra.mem_restrictScalars,
    Algebra.adjoin_singleton_eq_range_aeval (Algebra.adjoin ℚ {z}) π] at hr
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hr
  exact valuation_aeval_eq_pow6 hz hPiNeZero hπ (by rintro rfl; exact hr0 (map_zero _))

theorem valuation_mem_field_pair_eq_zpow (hz : HasTranscendentalResidue2 O z) (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    {w : K} (hw : w ∈ ℚ⟮π, z⟯) (hw0 : w ≠ 0) :
    ∃ m : ℤ, O.valuation w = O.valuation π ^ m := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hw
  have hr0 : r ≠ 0 := by rintro rfl; simp at hw0
  have hs0 : s ≠ 0 := by rintro rfl; simp at hw0
  obtain ⟨t, ht⟩ := valuation_mem_adjoin_pair_eq_pow hz hPiNeZero hπ hr hr0
  obtain ⟨u, hu⟩ := valuation_mem_adjoin_pair_eq_pow hz hPiNeZero hπ hs hs0
  refine ⟨t - u, ?_⟩
  rw [map_div₀, ht, hu, zpow_sub₀ ((Valuation.ne_zero_iff _).2 hPiNeZero), zpow_natCast, zpow_natCast]

omit [CharZero K] in
theorem exists_bounded_pow_valuation_eq_zpow (hPiNeZero : π ≠ 0) {w : K} (hw0 : w ≠ 0) {p : K[X]} (hp : p.Monic)
    (hAux3 : p.eval w = 0)
    (hc : ∀ i ∈ p.support, ∃ m : ℤ, O.valuation (p.coeff i) = O.valuation π ^ m) :
    ∃ k, 0 < k ∧ k ≤ p.natDegree ∧ ∃ m : ℤ, O.valuation w ^ k = O.valuation π ^ m := by
  classical
  have hγ : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hPiNeZero
  have hW : O.valuation w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have hWitness : ∀ i ∈ p.support, O.valuation (p.coeff i * w ^ i) ≠ 0 := fun i hi => by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (mem_support_iff.1 hi)) (pow_ne_zero _ hW)
  obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => O.valuation (p.coeff i * w ^ i))
    ⟨p.natDegree, natDegree_mem_support_of_nonzero hp.ne_zero⟩
  obtain ⟨i, hi, hle⟩ : ∃ i ∈ p.support \ {j},
      O.valuation (p.coeff j * w ^ j) ≤ O.valuation (p.coeff i * w ^ i) := by
    by_contra! H
    have h0 := Valuation.map_sum_eq_of_lt O.valuation hj H
    have hsum : p.eval w = ∑ i ∈ p.support, p.coeff i * w ^ i := by rw [eval_eq_sum, sum_def]
    rw [← hsum, hAux3, map_zero] at h0
    exact hWitness j hj h0.symm
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  have heq := le_antisymm (hmax i hi.1) hle
  obtain ⟨a, ha⟩ := hc i hi.1
  obtain ⟨b, hb⟩ := hc j hj
  rw [map_mul, map_mul, map_pow, map_pow, ha, hb] at heq
  have hi' := le_natDegree_of_mem_supp i hi.1
  have hj' := le_natDegree_of_mem_supp j hj
  rcases lt_or_gt_of_ne hi.2 with h | h
  · refine ⟨j - i, by omega, by omega, a - b, ?_⟩
    rw [show j = i + (j - i) by omega, pow_add] at heq
    rw [zpow_sub₀ hγ, eq_div_iff (zpow_ne_zero _ hγ)]
    apply mul_left_cancel₀ (pow_ne_zero i hW)
    rw [mul_comm (O.valuation w ^ i) (O.valuation π ^ a), heq]
    ac_rfl
  · refine ⟨i - j, by omega, by omega, b - a, ?_⟩
    rw [show i = j + (i - j) by omega, pow_add] at heq
    rw [zpow_sub₀ hγ, eq_div_iff (zpow_ne_zero _ hγ)]
    apply mul_left_cancel₀ (pow_ne_zero j hW)
    rw [mul_comm (O.valuation w ^ j) (O.valuation π ^ b), ← heq]
    ac_rfl

theorem algebraic_over_independent_pair (P : TwoVariableDifferentialCoordinates K) {a b : K}
    (hab : AlgebraicIndependent ℚ ![a, b]) : Algebra.IsAlgebraic ℚ⟮a, b⟯ K := by
  have hP : IsTranscendenceBasis ℚ ![P.x, P.y] := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨P.independent, ?_⟩
    rw [Matrix.range_cons_cons_empty, ← isAlgebraic_adjoin_iff_top]
    exact ⟨P.logDeriv6⟩
  have hb : IsTranscendenceBasis ℚ ![a, b] :=
    hab.isTranscendenceBasis_of_trdeg_le_of_finite hP.cardinalMk_eq_trdeg.symm.le
  have h := hb.isAlgebraic_field
  rwa [Matrix.range_cons_cons_empty] at h

theorem finite_dimensional_of_algebraic_intermediate (P : TwoVariableDifferentialCoordinates K) [FiniteDimensional ℚ⟮P.x, P.y⟯ K]
    (L : IntermediateField ℚ K) [Algebra.IsAlgebraic L K] : FiniteDimensional L K := by
  let M : IntermediateField L K := IntermediateField.adjoin L {P.x, P.y}
  have hM : FiniteDimensional L M :=
    finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hle : ℚ⟮P.x, P.y⟯ ≤ M.restrictScalars ℚ := by
    rw [adjoin_le_iff]
    exact subset_adjoin L _
  let : Algebra ℚ⟮P.x, P.y⟯ M := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ⟮P.x, P.y⟯ M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional M K := Module.Finite.right ℚ⟮P.x, P.y⟯ M K
  exact Module.Finite.trans M K

end UniformizerWithAlgebraicGenerationExists

open UniformizerWithAlgebraicGenerationExists in
theorem exists_uniformizer_with_algebraic_generation : UniformizerWithAlgebraicGenerationExists := by
  classical
  intro K _ _ P O z hfin hO hz
  set v := O.valuation
  obtain ⟨a, ha⟩ : ∃ a : K, a ∉ O := by
    by_contra! h
    exact hO (eq_top_iff.2 fun x _ => h x)
  have ha0 : a ≠ 0 := fun h => ha (h ▸ O.zero_mem)
  have hInvANeZero : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hπ₀ : v a⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h => ha ((O.valuation_le_one_iff a).1 h))
  have hγ : v a⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).2 hInvANeZero
  have := algebraic_over_independent_pair P (algebraicIndependent_pi_z hz hInvANeZero hπ₀)
  have := finite_dimensional_of_algebraic_intermediate P ℚ⟮a⁻¹, z⟯
  set n := Module.finrank ℚ⟮a⁻¹, z⟯ K
  have key : ∀ w : K, w ≠ 0 → ∃ m : ℤ, v w ^ n.factorial = v a⁻¹ ^ m := by
    intro w hw0
    have hint : IsIntegral ℚ⟮a⁻¹, z⟯ w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
    obtain ⟨k, hkReal, hUpper13, m, hm⟩ := exists_bounded_pow_valuation_eq_zpow hInvANeZero hw0
      (p := (minpoly ℚ⟮a⁻¹, z⟯ w).map (algebraMap ℚ⟮a⁻¹, z⟯ K)) ((minpoly.monic hint).map _)
      (by rw [eval_map_algebraMap, minpoly.aeval]) (fun i hi => by
        rw [mem_support_iff] at hi
        rw [coeff_map] at hi ⊢
        exact valuation_mem_field_pair_eq_zpow hz hInvANeZero hπ₀ ((minpoly ℚ⟮a⁻¹, z⟯ w).coeff i).2 hi)
    rw [natDegree_map] at hUpper13
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hkReal (hUpper13.trans (minpoly.natDegree_le w))
    refine ⟨m * q, ?_⟩
    rw [hq, pow_mul, hm, zpow_mul, zpow_natCast]
  have hN : 0 < n.factorial := Nat.factorial_pos n
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ w : K, w ≠ 0 ∧ v w ^ n.factorial = v a⁻¹ ^ (m : ℤ) :=
    ⟨n.factorial, hN, a⁻¹, hInvANeZero, by rw [zpow_natCast]⟩
  obtain ⟨hpos, π, hPiNeZero, hPiSpec⟩ := Nat.find_spec hex
  have hlt : ∀ m : ℕ, 0 < m → v a⁻¹ ^ (m : ℤ) < 1 := fun m hm => by
    rw [zpow_natCast]
    exact pow_lt_one₀ zero_le hπ₀ hm.ne'
  have hπ : v π < 1 := by
    by_contra! h
    exact (one_le_pow₀ h).not_gt (hPiSpec ▸ hlt _ hpos)
  refine ⟨π, hPiNeZero, hπ, fun w hw => ?_, (algebraic_over_independent_pair P
    (algebraicIndependent_pi_z hz hPiNeZero hπ)).isAlgebraic⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [zero_div]
    exact O.zero_mem
  obtain ⟨m, hm⟩ := key w hw0
  have hNSetAux : v w ^ n.factorial < 1 := pow_lt_one₀ zero_le hw hN.ne'
  have hm0 : 0 < m := by
    by_contra! h
    have h1 : (1 : O.ValueGroup) ≤ v a⁻¹ ^ m := by
      rw [← zpow_zero (v a⁻¹)]
      exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hγ) hπ₀.le h
    exact (hm ▸ hNSetAux).not_ge h1
  have hMin2 : Nat.find hex ≤ m.toNat :=
    Nat.find_min' hex ⟨by omega, w, hw0, by rw [hm, Int.toNat_of_nonneg hm0.le]⟩
  have hle : v w ^ n.factorial ≤ v π ^ n.factorial := by
    rw [hm, hPiSpec]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hγ) hπ₀.le (by omega)
  have hPiValBound : v w ≤ v π := le_of_pow_le_pow_left₀ hN.ne' zero_le hle
  apply O.mem_of_valuation_le_one
  rw [map_div₀]
  exact div_le_one_of_le₀ hPiValBound zero_le

end ArithmeticCore.Deduction2.RationalValues2
