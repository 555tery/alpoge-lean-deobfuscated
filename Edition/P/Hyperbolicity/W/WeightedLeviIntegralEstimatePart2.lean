/- Reading edition
Uses weighted integration by parts and an antisymmetric sum identity to bound the
integrated Levi form by squared derivative terms for compactly supported smooth test
functions.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WeightedWirtingerIntegrationByParts
import P.Hyperbolicity.W.WirtingerDerivativeCommutation
import P.Hyperbolicity.L.LeviFormWirtingerExpansion

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open ArithmeticCore.Hyperbolic2.WeightedWirtingerAdjoint ArithmeticCore.Hyperbolic2.WirtingerCommutation ArithmeticCore.Hyperbolic2.LeviFormWirtingerExpansion

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private theorem contDiff_partial {g : ComplexVec n → ℂ} (hg : ContDiff ℝ ∞ g) (u : ComplexVec n) :
    ContDiff ℝ ∞ (fun z => exists_conjugating g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold exists_conjugating
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem contDiff_dbar {g : ComplexVec n → ℂ} (hg : ContDiff ℝ ∞ g) (u : ComplexVec n) :
    ContDiff ℝ ∞ (fun z => wirtingerDbar g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold wirtingerDbar
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem fderiv_eq_zero_of_notMem_tsupport {g : ComplexVec n → ℂ} {y : ComplexVec n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem partial_eq_zero_of_notMem_tsupport {g : ComplexVec n → ℂ} {y : ComplexVec n} (hy : y ∉ tsupport g) (u : ComplexVec n) :
    exists_conjugating g y u = 0 := by
  simp [exists_conjugating, fderiv_eq_zero_of_notMem_tsupport hy]

private theorem dbar_eq_zero_of_notMem_tsupport {g : ComplexVec n → ℂ} {y : ComplexVec n} (hy : y ∉ tsupport g) (u : ComplexVec n) :
    wirtingerDbar g y u = 0 := by
  simp [wirtingerDbar, fderiv_eq_zero_of_notMem_tsupport hy]

private theorem hasCompactSupport_dbar {g : ComplexVec n → ℂ} (hg : HasCompactSupport g) (u : ComplexVec n) :
    HasCompactSupport (fun z => wirtingerDbar g z u) :=
  HasCompactSupport.intro hg fun _ hy => dbar_eq_zero_of_notMem_tsupport hy u

private theorem integrable_of_zero_outside_compact {f : ComplexVec n → ℂ} {K : Set (ComplexVec n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

private theorem weighted_partial_pairing_identity2 {φ : ComplexVec n → ℝ} {A B : ComplexVec n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (hACompact : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : ComplexVec n) :
    ∫ y, (exists_conjugating A y u - exists_conjugating (fun z => (φ z : ℂ)) y u * A y) *
        conj (exists_conjugating B y v - exists_conjugating (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, wirtingerDbar A y v * conj (wirtingerDbar B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => exists_conjugating B z v - exists_conjugating (fun x => (φ x : ℂ)) z v * B z) :=
    (contDiff_partial hB v).sub ((contDiff_partial hφc v).mul hB)
  have hC := contDiff_dbar hB u
  have hNonneg := hA.continuous
  have hB0 := hB.continuous
  have hCNonneg := hC.continuous
  have hOneLe2 := (contDiff_partial hC v).continuous
  have hQ := (contDiff_dbar (contDiff_partial hφc v) u).continuous
  have hP := (contDiff_partial hφc v).continuous
  have hD := (contDiff_dbar hA v).continuous
  rw [weighted_wirtinger_integration_by_parts hφ hA hACompact hG u]
  have h3 := weighted_wirtinger_integration_by_parts hφ hC (hasCompactSupport_dbar hBc u) hA v
  have key : ∀ y, A y * conj (wirtingerDbar (fun z => exists_conjugating B z v - exists_conjugating (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((exists_conjugating (fun z => wirtingerDbar B z u) y v - exists_conjugating (fun x => (φ x : ℂ)) y v * wirtingerDbar B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [wirtingerDbar_twisted_dz_real_eq hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have one_le_I_two : Integrable fun y => conj ((exists_conjugating (fun z => wirtingerDbar B z u) y v - exists_conjugating (fun x => (φ x : ℂ)) y v *
      wirtingerDbar B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrable_of_zero_outside_compact hACompact (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have alpha_add_three_le_two_pow_I_two : Integrable fun y => A y * conj (B y) *
      conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrable_of_zero_outside_compact hACompact (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub one_le_I_two alpha_add_three_le_two_pow_I_two, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (wirtingerDbar B y u * conj (wirtingerDbar A y v) * (Real.exp (-φ y) : ℂ)) =
      wirtingerDbar A y v * conj (wirtingerDbar B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem integral_double_sum {f : Fin n → Fin n → ComplexVec n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem half_sum_sq_antisymm_eq (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem levi_eq_sum_mixed_partials {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : ComplexVec n) :
    (leviForm2 φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (restrictToVar k)) y (restrictToVar j)) := by
  have h := congrArg conj (levi_form_eq_hermitian_sum hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem weighted_levi_integral_estimate : hormanderBasicEstimate := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have hOneLeZ2 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, exists_conjugating (α j) y u = 0 := fun y hy j => partial_eq_zero_of_notMem_tsupport (h0 y hy j)
  have topGram : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, wirtingerDbar (α j) y u = 0 := fun y hy j => dbar_eq_zero_of_notMem_tsupport (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => exists_conjugating (α j) y u := fun j u => (contDiff_partial (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => wirtingerDbar (α j) y u := fun j u => (contDiff_dbar (hs j) u).continuous
  have finiteness_branch_of_auxiliary_results : ∀ u, Continuous fun y => exists_conjugating (fun z => (φ z : ℂ)) y u := fun u => (contDiff_partial hφc u).continuous
  have slotLabels : ∀ u v, Continuous fun y => wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (contDiff_dbar (contDiff_partial hφc u) v).continuous
  have hEq7 : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have integrableOn_sum_div_prod_erase : ∀ f : ComplexVec n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrable_of_zero_outside_compact hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖wirtingerDbar (α k) y (restrictToVar j) - wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, leviForm2 φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖wirtingerDbar (α k) y (restrictToVar j) - wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * conj (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α j) y (restrictToVar k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := half_sum_sq_antisymm_eq (fun j k => wirtingerDbar (α j) y (restrictToVar k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have shiftedPoint : ∀ y, (((∑ j, ∑ k, ‖wirtingerDbar (α j) y (restrictToVar k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α j) y (restrictToVar k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have hPlaceLPos : ∀ y, ((leviForm2 φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (restrictToVar k)) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, levi_eq_sum_mixed_partials hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, shiftedPoint, hPlaceLPos]
  have hTerm2 : Integrable fun y => (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * conj (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [z0 y hy, hOneLeZ2 y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α j) y (restrictToVar k))) * (Real.exp (-φ y) : ℂ) :=
    integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [topGram y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j))) * (Real.exp (-φ y) : ℂ) :=
    integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [topGram y hy]
  have hIntegrableSq : Integrable fun y => (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * conj (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α j) y (restrictToVar k))) * (Real.exp (-φ y) : ℂ) := hTerm2.add iN
  rw [integral_sub hIntegrableSq iM, integral_add hTerm2 iN]
  have totalDepth : ∀ j k, Integrable fun y => (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y) * conj (exists_conjugating (α k) y (restrictToVar k) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [z0 y hy, hOneLeZ2 y hy]
  have one_le_I_two : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (restrictToVar k)) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have alpha_add_three_le_two_pow_I_two : ∀ j k, Integrable fun y => wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableOn_sum_div_prod_erase _ (by fun_prop) fun y hy => by simp [topGram y hy]
  have e1 : ∀ y, (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * conj (∑ j, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y) * conj (exists_conjugating (α k) y (restrictToVar k) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [integral_double_sum totalDepth, integral_double_sum one_le_I_two, integral_double_sum alpha_add_three_le_two_pow_I_two]
  have hp : ∀ j k, ∫ y, (exists_conjugating (α j) y (restrictToVar j) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar j) * α j y) * conj (exists_conjugating (α k) y (restrictToVar k) - exists_conjugating (fun z => (φ z : ℂ)) y (restrictToVar k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (restrictToVar k)) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, wirtingerDbar (α j) y (restrictToVar k) * conj (wirtingerDbar (α k) y (restrictToVar j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => weighted_partial_pairing_identity2 hφ (hs j) (hc j) (hs k) (hc k) (restrictToVar j) (restrictToVar k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end ArithmeticCore.Hyperbolic2
