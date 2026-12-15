/- Reading edition
Shows that a Monge–Ampère lower bound forces a nonnegative Levi form, and deduces that
viscosity Monge–Ampère subsolutions with positive constant are plurisubharmonic given the
viscosity characterization.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.ViscosityMongeAmperePsh

private lemma leviForm_real_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : leviForm2 f y (t • v) = t ^ 2 * leviForm2 f y v := by
  unfold leviForm2
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma levi_nonneg_of_mongeAmpere_bound {n : ℕ} {c : ℝ} (hc : 0 < c) {f : ComplexVec n → ℝ}
    {y : ComplexVec n} (hd : hasMongeAmpereLowerBound c f y) (v : ComplexVec n) : 0 ≤ leviForm2 f y v := by
  by_contra hneg
  push Not at hneg
  set L := leviForm2 f y v with hLDef
  have hVNeZero : v ≠ 0 := by
    rintro rfl
    simp [L, leviForm2] at hneg
  obtain ⟨j₀, hjZero⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hVNeZero (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, leviForm2 f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with haDef
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have hT0 : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have hSq : t ^ 2 = T := Real.sq_sqrt hT0
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have hDetAux4 : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, leviForm2 f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, leviForm_real_smul]
  have hPowLe : 1 < c * ‖M.det‖ ^ 2 := by
    rw [hDetAux4, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hSq, ← haDef]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have hControl4 := hd M hPowLe
  rw [hsum, hSq] at hControl4
  have hTLe4 : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem psh_of_viscosity_mongeAmpere (hP : viscosityPshEquivalence) {n : ℕ} {Ω : Set (ComplexVec n)} {w : ComplexVec n → ℝ} {c : ℝ}
    (hSubset50 : IsOpen Ω) (hw : IsExpBounded2 Ω w) (hc : 0 < c) (hd : isViscosityMongeAmpereBound Ω c w) : isPlurisubharmonic Ω w := by
  refine (hP n Ω w hSubset50 hw).1 ?_
  intro y hy ψ hψ hmax v
  exact levi_nonneg_of_mongeAmpere_bound hc (hd y hy ψ hψ hmax) v

end ArithmeticCore.Hyperbolic2.ViscosityMongeAmperePsh
