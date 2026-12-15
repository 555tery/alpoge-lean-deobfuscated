/- Reading edition
Uses logarithmic lattice membership at every valuation ring to bound each finite-place
contribution by zero and deduces nonpositivity of their sum.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ArtinSchreier

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace height_bound_of_log_lattice

variable {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}

theorem productMap_injective :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K F F)
      (IsScalarTower.toAlgHom K K F) = (Algebra.TensorProduct.rid K K F).toAlgHom := by
    ext a
    simp
  rw [h]
  exact (Algebra.TensorProduct.rid K K F).injective

theorem finite_place_term_nonpos_of_log [NumberField K] (m : ImportedTopFormModel K F g)
    (hlog : ∀ O : ValuationSubring F, InLogLattice2 O 1 (m.formIn2 K F))
    (w : HeightOneSpectrum (𝓞 K)) : m.finLogNorm2 w ≤ 0 := by
  unfold ImportedTopFormModel.finLogNorm2
  refine iInf_le_of_le K ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id K) ?_
  refine iInf_le_of_le F ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le (Algebra.id F) ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le inferInstance ?_
  refine iInf_le_of_le w ?_
  refine iInf_le_of_le productMap_injective ?_
  refine iInf_le_of_le ?_ ?_
  · simp
  refine iInf_le_of_le (fun c => by simp) ?_
  refine iSup_le fun O => iSup_le fun _ => iSup_le fun _ => ?_
  refine sInf_le_of_le (b := ((0 : ℝ) : EReal)) ⟨0, ⟨1, one_ne_zero, ?_, ?_⟩, rfl⟩ le_rfl
  · simpa using hlog O
  · simp [normalizedLogAbs2, placeOrder2]

end height_bound_of_log_lattice

theorem height_bound_of_log_lattice : HeightLowerBoundFromVolume := by
  intro K F _ _ _ _ g m V hV hSup4 hlog
  have hfin : m.finLogNormSum2 ≤ 0 := by
    unfold ImportedTopFormModel.finLogNormSum2
    have h0 : ∑' w : HeightOneSpectrum (𝓞 K), (m.finLogNorm2 w).toENNReal = 0 :=
      ENNReal.tsum_eq_zero.mpr fun w =>
        EReal.toENNReal_of_nonpos (height_bound_of_log_lattice.finite_place_term_nonpos_of_log m hlog w)
    rw [h0]
    simp
    exact EReal.coe_ennreal_nonneg _
  have hPointwise : ∀ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) ≤
      ((Real.log V / 2 : ℝ) : EReal) := by
    intro s
    have h1 : ENNReal.log (m.archSqNorm2 s) ≤ (Real.log V : EReal) := by
      rw [← ENNReal.log_ofReal_of_pos hV]
      exact ENNReal.log_le_log (hSup4 s)
    calc ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s)
        ≤ ((1 / 2 : ℝ) : EReal) * (Real.log V : EReal) :=
          mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
      _ = ((Real.log V / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_mul]
          congr 1
          ring
  have hLogSumLe8 : ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s) ≤
      ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
    calc ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s)
        ≤ ∑ _s : K →+* ℂ, ((Real.log V / 2 : ℝ) : EReal) :=
          Finset.sum_le_sum fun s _ => hPointwise s
      _ = ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := by
          rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, ← EReal.coe_nsmul,
            _root_.nsmul_eq_mul]
  unfold ImportedTopFormModel.relFaltingsHeight2
  rw [EReal.le_neg, ← EReal.coe_neg]
  calc m.finLogNormSum2 + ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm2 s)
      ≤ 0 + ((finrank ℚ K * (Real.log V / 2) : ℝ) : EReal) := add_le_add hfin hLogSumLe8
    _ = ((-(finrank ℚ K * (-Real.log V / 2)) : ℝ) : EReal) := by
        rw [zero_add]
        congr 1
        ring

end ArithmeticCore.AbelianHeights2.ArtinSchreier
