/- Reading edition
Shows that an integral element with separating residue inherits separating reduction from
an existing parameter and obtains such a parameter over a field of good reduction.
-/

module
public import P.Arithmetic.R.ReducedDerivationsAndSeparatingParameters

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem IsSeparatingReduction.deriv_valuation_eq_one {x z : L} (hx : R.IsSeparatingReduction x) (hz : z ∈ R.W)
    (hs : IsSeparatingElement residueField6 (R.residueMap8 z)) : R.valuation4 (derivativeWrt k x z) = 1 := by
  refine reduce_ne_zero_iff_valuation_eq_one.1 ?_
  rw [hx.mapDeriv z hz]
  exact (isSeparating_iff_derivative_ne_zero hx.reductionCondition).1 hs

theorem IsSeparatingReduction.of_separating_residue {x z : L} (hx : R.IsSeparatingReduction x) (hz : z ∈ R.W)
    (hs : IsSeparatingElement residueField6 (R.residueMap8 z)) : R.IsSeparatingReduction z := by
  have hw := hx.deriv_valuation_eq_one hz hs
  have hw0 : derivativeWrt k x z ≠ 0 := fun h => by simp [h] at hw
  have hzs : IsSeparatingElement k z := (isSeparating_iff_derivative_ne_zero hx.isSeparating).2 hw0
  have hquot : ∀ f, derivativeWrt k z f = derivativeWrt k x f / derivativeWrt k x z := fun f => by
    rw [derivative_chain_rule2 hx.isSeparating hzs f, mul_div_cancel_left₀ _ hw0]
  refine ⟨hz, hzs, hs, fun f hf => ?_, fun f hf => ?_⟩
  · rw [hquot]
    exact (div_mem_and_reduce_div (hx.derivMem f hf) hw).1
  · rw [hquot, (div_mem_and_reduce_div (hx.derivMem f hf) hw).2, hx.mapDeriv f hf, hx.mapDeriv z hz,
      derivative_chain_rule2 hx.reductionCondition hs (R.residueMap8 f),
      mul_div_cancel_left₀ _ ((isSeparating_iff_derivative_ne_zero hx.reductionCondition).1 hs)]

theorem IsGoodReduction.separating_reduction_of_residue [CharZero k] (h : R.IsGoodReduction) {z : L}
    (hs : IsSeparatingElement residueField6 (R.residueMap8 z)) : R.IsSeparatingReduction z := by
  obtain ⟨x, hx⟩ := h.exists_separating_reduction
  have hz : z ∈ R.W := by
    by_contra hz
    rw [reduce_of_not_mem hz] at hs
    exact hs.1 isAlgebraic_zero
  exact hx.of_separating_residue hz hs

theorem IsGoodReductionOver.exists_separating_reduction [CharZero k] {K : Type} [Field K] [Algebra K L] (h : R.IsGoodReductionOver K) :
    ∃ z : K, R.IsSeparatingReduction (algebraMap K L z) := by
  obtain ⟨x0, hx0⟩ := h.exists_base_element
  have hg : R.IsGoodReduction := ⟨⟨_, hx0⟩, h.genusEq⟩
  obtain ⟨x, hx⟩ := hg.exists_separating_reduction
  obtain ⟨f, hf⟩ : ∃ f : K, derivativeWrt residueField6 (R.residueMap8 x) (R.residueMap8 (algebraMap K L f)) ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have hKer : ∀ b ∈ adjoin residueField6 (Set.range fun f : K => R.residueMap8 (algebraMap K L f)),
        derivativeWrt residueField6 (R.residueMap8 x) b = 0 := by
      intro b hb
      induction hb using IntermediateField.adjoin_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact imported_bound_spec f
      | algebraMap a => exact (derivativeWrt residueField6 (R.residueMap8 x)).map_algebraMap a
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | inv a _ ha => rw [Derivation.leibniz_inv, ha, smul_zero]
      | mul a b _ _ ha hb => rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    have h1 := hKer (R.residueMap8 x) (by rw [h.heightBound22]; exact IntermediateField.mem_top)
    rw [derivative_self hx.reductionCondition] at h1
    exact one_ne_zero h1
  exact ⟨f, hg.separating_reduction_of_residue ((isSeparating_iff_derivative_ne_zero hx.reductionCondition).2 hf)⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
