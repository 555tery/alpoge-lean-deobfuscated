/- Reading edition
Constructs regular functions detecting controlled approximation by their orders after
reduction and obtains a specialization map compatible with suitable good reduction
parameters.
-/

module
public import P.Arithmetic.U.UniqueControlledPointReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

open Classical in
theorem IsGoodReductionParameter.exists_regular_order_indicator {t : L} (ht : R.IsGoodReductionParameter t) (hg : genus2 k L = genus2 residueField6 boundedField)
    {P : Place2 k L} {Q : Place2 residueField6 boundedField} (hP : P.1 t ≤ 1) (hQ : Q.1 (R.residueMap8 t) ≤ 1) :
    ∃ a ∈ affineRegularRing k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.residueMap8 a ≠ 0 ∧
      Q.ord2 (R.residueMap8 a) = if R.IsCompatiblePointReduction t P Q then 1 else 0 := by
  have htMemW : t ∈ R.W := ht.mem
  have htRegular : t ∈ affineRegularRing k t := mem_affine_regular_ring.2 fun _ h => h
  by_cases hWitness : P.ev t ∈ R.baseValuationSubring
  · obtain ⟨Q', hQ'⟩ := ht.exists_compatible_point_reduction hg hP hWitness
    have hNonneg6 : R.residueMap8 t ≠ 0 := fun e => ht.transcendental (by rw [e]; exact isAlgebraic_zero)
    obtain ⟨m₀, hm⟩ := eventually_exists_simple_zero_section ht.transcendental hQ'.hBallLeOne
    obtain ⟨b, hbMem5, hbNeZero, hRootQ2, hUniform⟩ := hm m₀ le_rfl {Q}
    have hbRegular : b ∈ affineRegularRing residueField6 (R.residueMap8 t) := ((mem_pole_space_iff_regular_both hNonneg6 m₀).1 hbMem5).1
    obtain ⟨f, hRegularAway, hResult3, hfb⟩ := ht.exists_lift_regular hg hbRegular
    have hPf : P.1 f ≤ 1 := mem_affine_regular_ring.1 hRegularAway P hP
    have homogeneousEvaluation : P.ev f ∈ R.baseValuationSubring := ht.ev_mem_base_valuation_subring hRegularAway hResult3 hP hWitness
    have hCoeff4 : algebraMap k L (P.ev f) ∈ R.W := ValuationSubring.mem_comap.1 homogeneousEvaluation
    have hubLt : Q'.1 b < 1 := (Q'.order_pos_iff_valuation_lt_one hbNeZero).1 (by rw [hRootQ2]; exact one_pos)
    have hres : R.residueMap8 (f - algebraMap k L (P.ev f)) = b := by
      rw [reduce_sub hResult3 hCoeff4, reduce_algebraMap, ← hQ'.hEvCompat f hRegularAway hResult3, hfb,
        (Q'.ev_eq_zero_iff_lt_one hubLt.le).2 hubLt, map_zero, sub_zero]
    refine ⟨f - algebraMap k L (P.ev f), sub_mem hRegularAway (Subalgebra.algebraMap_mem _ _), sub_mem hResult3 hCoeff4,
      P.valuation_sub_ev_lt_one hPf, by rw [hres]; exact hbNeZero, ?_⟩
    rw [hres]
    by_cases hQLe3 : Q = Q'
    · subst hQLe3
      rw [ite_eq_left hQ', hRootQ2]
    · have hn : ¬R.IsCompatiblePointReduction t P Q := fun h => hQLe3 (ht.controlled_approx_unique hg h hQ')
      rw [ite_eq_right hn, hUniform Q (Finset.mem_singleton_self _) hQLe3, Finsupp.smul_apply,
        pole_divisor_eq_zero_iff.2 hQ, smul_zero, neg_zero]
  · have hc0 : P.ev t ≠ 0 := fun e => hWitness (e ▸ zero_mem _)
    have hCoeff4 : algebraMap k L (P.ev t) ∉ R.W := fun h => hWitness (ValuationSubring.mem_comap.2 h)
    have hValLtOne9 : R.valuation4 (algebraMap k L (P.ev t)⁻¹) < 1 := by
      rw [map_inv₀]
      exact (R.valuation4.one_lt_val_iff ((_root_.map_ne_zero _).2 hc0)).1
        (not_le.1 fun h => hCoeff4 (mem_iff_valuation_le_one.2 h))
    have hInvEvalMemW : algebraMap k L (P.ev t)⁻¹ ∈ R.W := mem_iff_valuation_le_one.2 hValLtOne9.le
    have hMulMem10 : algebraMap k L (P.ev t)⁻¹ * t ∈ R.W := mul_mem hInvEvalMemW htMemW
    have hProdBound : R.residueMap8 (algebraMap k L (P.ev t)⁻¹ * t) = 0 := by
      rw [reduce_eq_zero_iff_valuation_lt_one2 hMulMem10, map_mul]
      exact mul_lt_one_of_lt_of_le hValLtOne9 (mem_iff_valuation_le_one.1 htMemW)
    have hres : R.residueMap8 (1 - algebraMap k L (P.ev t)⁻¹ * t) = 1 := by
      rw [reduce_sub (one_mem _) hMulMem10, hProdBound, reduce_one2, sub_zero]
    have ha : 1 - algebraMap k L (P.ev t)⁻¹ * t =
        -(algebraMap k L (P.ev t)⁻¹ * (t - algebraMap k L (P.ev t))) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      ring
    refine ⟨1 - algebraMap k L (P.ev t)⁻¹ * t,
      sub_mem (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ _) htRegular),
      sub_mem (one_mem _) hMulMem10, ?_, by rw [hres]; exact one_ne_zero, ?_⟩
    · rw [ha, Valuation.map_neg, map_mul, P.2.2 _ (inv_ne_zero hc0), one_mul]
      exact P.valuation_sub_ev_lt_one hP
    · rw [ite_eq_right fun h => hWitness h.ev_mem_base_valuation_subring, hres]
      simp [Place2.ord2]

theorem IsGoodReduction.exists_specialization_map (h : R.IsGoodReduction) : ∃ sp : Place2 k L → Place2 residueField6 boundedField, ∀ Q : Place2 residueField6 boundedField, ∃ t : L,
    R.IsGoodReductionParameter t ∧ Q.1 (R.residueMap8 t) ≤ 1 ∧ ∀ P, R.IsCompatiblePointReduction t P Q → sp P = Q := by
  obtain ⟨x, hx⟩ := h.exists_base_element
  have hg := h.genusEq
  have hx0 : x ≠ 0 := fun e => hx.transcendental (by rw [e, reduce_zero2]; exact isAlgebraic_zero)
  have hxNe2 : R.residueMap8 x ≠ 0 := fun e => hx.transcendental (by rw [e]; exact isAlgebraic_zero)
  have hEvalMulInv : ∀ P : Place2 k L, P.1 x ≤ 1 → P.1 x⁻¹ ≤ 1 → P.ev x * P.ev x⁻¹ = 1 := fun P h1 h2 => by
    rw [← P.ev_mul h1 h2, mul_inv_cancel₀ hx0]
    exact P.ev_eq_of_residue (by simp)
  have key : ∀ P : Place2 k L, ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.baseValuationSubring) →
      P.1 x⁻¹ ≤ 1 ∧ P.ev x⁻¹ ∈ R.baseValuationSubring := by
    intro P hP
    by_cases h1 : P.1 x ≤ 1
    · have homogeneousEvaluation : P.ev x ∉ R.baseValuationSubring := fun h2 => hP ⟨h1, h2⟩
      have hNonzero : P.ev x ≠ 0 := fun e => homogeneousEvaluation (e ▸ zero_mem _)
      have hx1 : P.1 x = 1 := le_antisymm h1 (not_lt.1 fun hl => hNonzero ((P.ev_eq_zero_iff_lt_one h1).2 hl))
      have hxi : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
      refine ⟨hxi, ?_⟩
      rw [eq_inv_of_mul_eq_one_right (hEvalMulInv P h1 hxi)]
      exact (R.baseValuationSubring.mem_or_inv_mem _).resolve_left homogeneousEvaluation
    · have hlt : P.1 x⁻¹ < 1 := by
        exact (P.1.one_lt_val_iff hx0).1 (not_le.1 h1)
      refine ⟨hlt.le, ?_⟩
      rw [(P.ev_eq_zero_iff_lt_one hlt.le).2 hlt]
      exact zero_mem _
  have ex : ∀ P : Place2 k L, ∃ Q : Place2 residueField6 boundedField, (P.1 x ≤ 1 ∧ P.ev x ∈ R.baseValuationSubring → R.IsCompatiblePointReduction x P Q) ∧
      (¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.baseValuationSubring) → R.IsCompatiblePointReduction x⁻¹ P Q) := by
    intro P
    by_cases hP : P.1 x ≤ 1 ∧ P.ev x ∈ R.baseValuationSubring
    · obtain ⟨Q, hQ⟩ := hx.exists_compatible_point_reduction hg hP.1 hP.2
      exact ⟨Q, fun _ => hQ, fun h => absurd hP h⟩
    · obtain ⟨Q, hQ⟩ := hx.inv2.exists_compatible_point_reduction hg (key P hP).1 (key P hP).2
      exact ⟨Q, fun h => absurd h hP, fun _ => hQ⟩
  choose sp homogeneous_eq_span_variable_pow using ex
  refine ⟨sp, fun Q => ?_⟩
  by_cases hQ : Q.1 (R.residueMap8 x) ≤ 1
  · exact ⟨x, hx, hQ, fun P hPQ => hx.controlled_approx_unique hg ((homogeneous_eq_span_variable_pow P).1 ⟨hPQ.le_one, hPQ.ev_mem_base_valuation_subring⟩) hPQ⟩
  · have hQi : Q.1 (R.residueMap8 x⁻¹) < 1 := by
      rw [reduce_inv]
      exact (Q.1.one_lt_val_iff hxNe2).1 (not_le.1 hQ)
    refine ⟨x⁻¹, hx.inv2, hQi.le, fun P hPQ => ?_⟩
    have hn : ¬(P.1 x ≤ 1 ∧ P.ev x ∈ R.baseValuationSubring) := by
      rintro ⟨h1, h2⟩
      have hmul := hEvalMulInv P h1 hPQ.le_one
      have h0 : R.reduceBase (P.ev x⁻¹) = 0 := by
        rw [← hPQ.hEvCompat x⁻¹ (mem_affine_regular_ring.2 fun _ h => h) hx.inv2.mem]
        exact (Q.ev_eq_zero_iff_lt_one hQi.le).2 hQi
      have e := congrArg R.baseMap9
        (show (⟨P.ev x, h2⟩ * ⟨P.ev x⁻¹, hPQ.ev_mem_base_valuation_subring⟩ : R.baseValuationSubring) = 1 from Subtype.ext hmul)
      rw [map_mul, map_one, ← reduceBase_coe, ← reduceBase_coe] at e
      rw [show ((⟨P.ev x⁻¹, hPQ.ev_mem_base_valuation_subring⟩ : R.baseValuationSubring) : k) = P.ev x⁻¹ from rfl, h0, mul_zero] at e
      exact zero_ne_one e
    exact hx.inv2.controlled_approx_unique hg ((homogeneous_eq_span_variable_pow P).2 hn) hPQ

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
