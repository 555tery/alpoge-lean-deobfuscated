/- Reading edition
Proves that wide scale parameters together with finite place data yield the interval
dimension model for the derivation and quadruple.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions
import P.Arithmetic.R.ResiduePropagationAlongForwardSteps
import P.Arithmetic.O.OcticApproximateDerivativeEstimates
import P.Arithmetic.N.NormalizedMinorFamilyBounds

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm.AlgebraicOrbits
    ArithmeticCore.GaussNorm.ComplexDegreeBound ArithmeticCore.GaussNorm.hKDLeW
    ArithmeticCore.GaussNorm.consequencesOfThetaComparison ArithmeticCore.GaussNorm.WellFormed

theorem intervalDimensionModel_of_wideScale : LocalApproximationFromComplex := by
  intro K F _ _ _ _ _ _ D a la h2
  show ComplexExists D → BaseHypotheses D a la → ResidueApproxStatement D a la
  intro hW hs G μ κ π hyPos one_le_y hG hμ hμ1 hsi hMapPowNe hκ hy0 hy1 hsAux7
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.presentedSubmodule.exists_nondegenerate_index 1 3 (by decide)
    intro h; apply this
    rw [derivativeBracket, hs.one, Derivation.map_one_eq_zero, h]; ring
  have hPos12 : a 1 ≠ 0 := hs.presentedSubmodule.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * StdModularFamily.m768693 D δ a 3 / algebraMap K F la - hyPos) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * StdModularFamily.m768693 D δ a 1) / (a 1 * algebraMap K F la) - one_le_y) / algebraMap K F π
  let base : Set F := {1, a 1, hyPos, one_le_y} ∪ Set.range a ∪ Set.range (fun ij : Fin 4 × Fin 4 =>
      normalizedDigitCombo D a la ij.1 ij.2) ∪
    Prod.snd '' G
  let pairing_radical_bound : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun ij : Fin 4 × Fin 4 => normalizedDigitCombo D a la ij.1 ij.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (pairing_radical_bound δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, hComparison5, hcov, hlast⟩ := hW base pairing_radical_bound hbf htf
  have hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation := fun x => (hComparison5 x).2
  have hc : ∀ x, DiophantineExamples.HasAdaptedDerivativeParameter (C.S x) ∅ := fun x => (hComparison5 x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have hA7 : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, normalizedDigitCombo D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : hyPos ∈ base ∧ one_le_y ∈ base := ⟨by simp [base], by simp [base]⟩
  have hCoeffBound2 : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have hTLeT : ∀ δ, a 1 ∈ pairing_radical_bound δ ∧ (a 1)⁻¹ ∈ pairing_radical_bound δ := fun δ =>
      ⟨by simp [pairing_radical_bound], by simp [pairing_radical_bound]⟩
  have hcov' : ∀ w ∈ gaussValuations K (a 1), ∃ x, (C.S x).projectedUnitValuation.IsEquiv w := fun w hw =>
    hcov (a 1) hA7 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := exists_gauss_vertex C core hN h1 hA7 (fun δ => (hTLeT δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, StructuralData C Y (a 1) 3 θ ∧ StructuralData C Y' (a 1) 3 θ :=
    NormalizedMinorFamilies.exists_neg_threshold_minor_families C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(hTLeT δ).1, (hTLeT δ).2, by simp [pairing_radical_bound], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [pairing_radical_bound, Y], by simp [pairing_radical_bound, Y']⟩
  have hFlat3 : ∀ z : C.V, ¬ isGaussVertex C (a 1) z → size2 ((C.S z).projectedUnitValuation (a 1)) = 0 →
      ∀ d, secondaryOrder ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) hPos12 (fun ⟨p, q⟩ => hz (mem_centered_of_sub_not_lt_one2 _ (hN z) p q)) h0 d,
        valuation_order_one5]
  have hsG : ∀ x, isGaussVertex C (a 1) x → (C.S x).projectedUnitValuation (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := OcticDerivativeEstimates.normalized_deriv_error_lt_one (C.S x) hx hs h2 hμ hμ1 hsi hMapPowNe hκ hπ hyPos one_le_y
    have hs1 : (C.S x).projectedUnitValuation ((algebraMap K F κ * quarticRelation a ^ 2 *
        normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact hsAux7 _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) / algebraMap K F π -
      ((algebraMap K F κ * quarticRelation a ^ 2 * normalizedDigitCombo D a la 0 2 / 2 - a 1 ^ 7 * hyPos - one_le_y) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := paired_scores_nonpos hF hF' hθ hPos12 hA7 hFlat3 hx0 hsG
  refine ⟨gaussFrame hc hcov' ⟨x0, hx0⟩, admissible_scale_of_edge_compatibility core hN hc hcov' ⟨x0, hx0⟩ G hD h1 hA7 hCoeffBound2
    (fun δ => ⟨(hTLeT δ).1, (hTLeT δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    growthFunction_of_grading hN hc hcov' ⟨x0, hx0⟩ hF hθ hPos12 hA7 (fun δ => by simp [pairing_radical_bound])
        (fun δ => by simp [pairing_radical_bound])
      (fun z => (hb z).1) hlast,
    growthFunction_of_grading hN hc hcov' ⟨x0, hx0⟩ hF' hθ hPos12 hA7 (fun δ => by simp [pairing_radical_bound])
        (fun δ => by simp [pairing_radical_bound])
      (fun z => (hb z).2) hlast,
    fun x => OcticDerivativeEstimates.normalized_deriv_error_lt_one (C.S x.1) x.2 hs h2 hμ hμ1 hsi hMapPowNe hκ hπ hyPos one_le_y⟩

end ArithmeticCore.GaussNorm
