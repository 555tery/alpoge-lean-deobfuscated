/- Reading edition
Expands the Levi form of a smooth real function as a Hermitian sum of conjugate and plain
coordinate products weighted by mixed Wirtinger derivatives, using complex-linearity and
conjugate-linearity of the Wirtinger parts.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.LeviFormWirtingerExpansion

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private lemma smul_eq_re_smul_add_im_smul_I (c : ℂ) (w : ComplexVec n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma I_smul_smul_eq (c : ℂ) (w : ComplexVec n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, smul_eq_re_smul_add_im_smul_I (I * c) w]
  simp

private lemma holo_part_smul (ℓ : ComplexVec n →L[ℝ] ℂ) (c : ℂ) (w : ComplexVec n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [I_smul_smul_eq, smul_eq_re_smul_add_im_smul_I c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma antiholo_part_smul (ℓ : ComplexVec n →L[ℝ] ℂ) (c : ℂ) (w : ComplexVec n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [I_smul_smul_eq, smul_eq_re_smul_add_im_smul_I c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma holo_part_linear_combination (ℓ : ComplexVec n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → ComplexVec n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => holo_part_smul ℓ (c k) (e k)

private lemma antiholo_part_linear_combination (ℓ : ComplexVec n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → ComplexVec n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => antiholo_part_smul ℓ (c k) (e k)

private lemma antiholo_deriv_linear_combination (f : ComplexVec n → ℂ) (y : ComplexVec n) (c : Fin n → ℂ) (e : Fin n → ComplexVec n) :
    wirtingerDbar f y (∑ k, c k • e k) = ∑ k, conj (c k) * wirtingerDbar f y (e k) :=
  antiholo_part_linear_combination (fderiv ℝ f y) c e

private lemma fderiv_holo_deriv_real {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : ComplexVec n) :
    fderiv ℝ (fun z => exists_conjugating (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have hFun : (fun z => exists_conjugating (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [exists_conjugating, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [hFun, hh.fderiv]
  simp
  ring

private lemma antiholo_deriv_holo_deriv_real {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : ComplexVec n) :
    wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [wirtingerDbar]
  rw [fderiv_holo_deriv_real hφ, fderiv_holo_deriv_real hφ]

private lemma levi_form_eq_mixed_wirtinger {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : ComplexVec n) :
    (leviForm2 φ y a : ℂ) = wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z a) y a := by
  rw [antiholo_deriv_holo_deriv_real hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [leviForm2]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma mixed_wirtinger_linear_combination {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : ComplexVec n) (c : Fin n → ℂ)
    (e : Fin n → ComplexVec n) :
    wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [antiholo_deriv_holo_deriv_real hφ]
  have h1 := holo_part_linear_combination (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := holo_part_linear_combination (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem levi_form_eq_hermitian_sum {φ : ComplexVec n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : ComplexVec n) :
    (leviForm2 φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z (restrictToVar k)) y (restrictToVar j) := by
  have ha : a = ∑ j, a j • restrictToVar j := by
    ext i
    simp [restrictToVar, Pi.single_apply]
  rw [levi_form_eq_mixed_wirtinger hφ]
  conv_lhs => rw [ha]
  rw [antiholo_deriv_linear_combination]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mixed_wirtinger_linear_combination hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end ArithmeticCore.Hyperbolic2.LeviFormWirtingerExpansion
