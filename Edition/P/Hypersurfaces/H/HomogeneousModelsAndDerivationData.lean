/- Reading edition
Combines a construction for homogeneous polynomial families with derivation criteria to
obtain auxiliary data under the given finite generation and transcendence basis
hypotheses.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.L.LocalLogarithmicDerivationFrames

open MvPolynomial ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2

theorem aux_data_of_model_and_derivations : Log2.ExistsModelForHomogeneousFamily → DerivationCriteria → FiniteLogDerivationChartCover := by
  intro lm hDA2 k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, isFormula_exists_le, segmentProduct, coord9⟩ := LogarithmicDerivationFrames.first fg t
  obtain ⟨δ, hδ⟩ := (hDA2 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, isFormula_exists_le, segmentProduct⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (isFormula_exists_le 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.chart2 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s hFrameSpec3 using fun b => LogarithmicDerivationFrames.exists_finite_valuation_unit_cover (A := Y.chart2 b) (P := fun σ => LogarithmicDerivationFrames.Frame2 p (Y.chart2 b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, hOneLeZ2, topGram, -, three_term_ratio_bound, derivativeFourthPowerValue⟩ := h b q u
    rw [← w]
    exact LogarithmicDerivationFrames.compare_of_coordinate_dependence rfl (LogarithmicDerivationFrames.derivation_eq_zero_of_ratios_eq_zero Y.auxProof Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (isFormula_exists_le _) (isFormula_exists_le _))) (fun i => ⟨(hOneLeZ2 i).1, (hOneLeZ2 i).2.1⟩) topGram three_term_ratio_bound (derivativeFourthPowerValue 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.chart2 (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (isFormula_exists_le _) (isFormula_exists_le _), fun a u => ?_, (d _).1⟩, (d _).2.1,
      (d _).2.2.trans_ne (pow_ne_zero _ (s _ _ (e.symm ν).2.2).1)⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := coord9 a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.chart2 (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := LogarithmicDerivationFrames.exists_ratio_chart_in_valuation_ring Y.x_ne O o
    obtain ⟨σ, u, v⟩ := hFrameSpec3 b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.chart2 ν.1, a ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, ?_⟩
    exact (congrArg O.valuation (d ⟨b, σ, u⟩).2.2).trans ((map_pow _ _ _).trans ((congrArg (· ^ p) v).trans (one_pow p)))

end SmoothHypersurfaces2
