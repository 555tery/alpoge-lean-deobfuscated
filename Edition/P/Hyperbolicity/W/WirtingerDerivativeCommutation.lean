/- Reading edition
Proves differentiability of Wirtinger derivatives of smooth functions and commutes the
antiholomorphic and holomorphic derivatives, including a twisted product rule for the
operator B ↦ ∂B − ∂φ·B.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.WirtingerCommutation

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

private lemma differentiable_fderiv_apply {B : ComplexVec n → ℂ} (hB : ContDiff ℝ ∞ B) (w : ComplexVec n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma fderiv_fderiv_apply_comm {B : ComplexVec n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : ComplexVec n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma fderiv_half_add_mul {f g : ComplexVec n → ℂ} {y : ComplexVec n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : ComplexVec n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma fderiv_half_sub_mul {f g : ComplexVec n → ℂ} {y : ComplexVec n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : ComplexVec n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma differentiable_wirtingerDz {B : ComplexVec n → ℂ} (hB : ContDiff ℝ ∞ B) (u : ComplexVec n) :
    Differentiable ℝ (fun z => exists_conjugating B z u) := by
  have h1 := differentiable_fderiv_apply hB u
  have h2 := differentiable_fderiv_apply hB (I • u)
  unfold exists_conjugating
  fun_prop

private lemma differentiable_wirtingerDbar {B : ComplexVec n → ℂ} (hB : ContDiff ℝ ∞ B) (v : ComplexVec n) :
    Differentiable ℝ (fun z => wirtingerDbar B z v) := by
  have h1 := differentiable_fderiv_apply hB v
  have h2 := differentiable_fderiv_apply hB (I • v)
  unfold wirtingerDbar
  fun_prop

theorem dbar_del_comm {B : ComplexVec n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : ComplexVec n) :
    wirtingerDbar (fun z => exists_conjugating B z u) y v = exists_conjugating (fun z => wirtingerDbar B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := differentiable_fderiv_apply hB u y
  have h2 := differentiable_fderiv_apply hB (I • u) y
  have h3 := differentiable_fderiv_apply hB v y
  have h4 := differentiable_fderiv_apply hB (I • v) y
  simp only [wirtingerDbar, exists_conjugating]
  rw [fderiv_half_sub_mul h1 h2, fderiv_half_sub_mul h1 h2, fderiv_half_add_mul h3 h4, fderiv_half_add_mul h3 h4]
  simp only [fderiv_fderiv_apply_comm hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem wirtingerDbar_twisted_dz_eq {P B : ComplexVec n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : ComplexVec n) :
    wirtingerDbar (fun z => exists_conjugating B z u - exists_conjugating P z u * B z) y v =
      exists_conjugating (fun z => wirtingerDbar B z v) y u - exists_conjugating P y u * wirtingerDbar B y v - wirtingerDbar (fun z => exists_conjugating P z u) y v * B y := by
  have hBAux3 := differentiable_wirtingerDz hB u y
  have hPEq2 := differentiable_wirtingerDz hP u y
  have hBAux := (hB.differentiable (by simp)) y
  rw [← dbar_del_comm hB]
  unfold wirtingerDbar
  have h : HasFDerivAt (fun z => exists_conjugating B z u - exists_conjugating P z u * B z) _ y :=
    hBAux3.hasFDerivAt.sub (hPEq2.hasFDerivAt.mul hBAux.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem wirtingerDbar_twisted_dz_real_eq {φ : ComplexVec n → ℝ} {B : ComplexVec n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : ComplexVec n) :
    wirtingerDbar (fun z => exists_conjugating B z u - exists_conjugating (fun x => (φ x : ℂ)) z u * B z) y v =
      exists_conjugating (fun z => wirtingerDbar B z v) y u - exists_conjugating (fun x => (φ x : ℂ)) y u * wirtingerDbar B y v -
        wirtingerDbar (fun z => exists_conjugating (fun x => (φ x : ℂ)) z u) y v * B y :=
  wirtingerDbar_twisted_dz_eq (ofRealCLM.contDiff.comp hφ) hB y u v

end ArithmeticCore.Hyperbolic2.WirtingerCommutation
