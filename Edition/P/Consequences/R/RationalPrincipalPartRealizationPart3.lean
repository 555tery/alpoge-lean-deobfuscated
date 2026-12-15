/- Reading edition
Proves uniqueness of matrix-indexed Fourier coefficients and characterizes membership in a
rational principal-part space by showing that realizable data are closed under linear
combinations.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums
import Mathlib.NumberTheory.ModularForms.QExpansion

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem coeffs_zero_of_qSeries_eq_zero {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n => a n * Function.Periodic.qParam (p : ℝ) τ ^ n) 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : cuspFunction (p : ℝ) (0 : ℍ → ℂ) = 0 := by
    funext z
    simp only [cuspFunction, Function.Periodic.cuspFunction, Pi.zero_apply]
    rcases eq_or_ne z 0 with rfl | hz
    · rw [Function.update_self]
      exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
    · rw [Function.update_of_ne hz]
      rfl
  have han : AnalyticAt ℂ (cuspFunction (p : ℝ) (0 : ℍ → ℂ)) 0 := by
    rw [h0]
    exact analyticAt_const
  have H := hasFPowerSeriesOnBall_cuspFunction (f := (0 : ℍ → ℂ)) (c := a) hp han
    (by simpa [smul_eq_mul] using h)
  rw [h0] at H
  have H0 := H.hasFPowerSeriesAt.eq_zero
  funext m
  have hm := congr_arg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff m) H0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hm
  exact hm.trans (by simp [FormalMultilinearSeries.coeff])

private theorem HasMatrixLaurentExpansion.increase_pole_bound {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : HasMatrixLaurentExpansion F A c) (B : ℕ) :
    HasMatrixLaurentExpansion F (A + B) c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hLow4, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m hm => hLow4 m (by push_cast at hm; omega), hcong⟩
  set q := Function.Periodic.qParam (p : ℝ) τ
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hLow4 _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  have h2 : HasSum (fun n : ℕ => c (((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ (n + B))
      (q ^ (A + B) * F X τ - ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) X * q ^ i) := by
    rw [hz, sub_zero]
    convert (hs τ).mul_left (q ^ B) using 1
    · funext n
      have e : ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A := by push_cast; ring
      rw [e, pow_add]
      ring
    · ring
  exact (hasSum_nat_add_iff' B).mp h2

theorem HasMatrixLaurentExpansion.coeffs_unique {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A A' : ℕ} {c c' : ℤ →
    Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (h : HasMatrixLaurentExpansion F A c) (h' : HasMatrixLaurentExpansion F A' c') : c = c' := by
  have e1 := h.increase_pole_bound A'
  have e2 := h'.increase_pole_bound A
  rw [Nat.add_comm A' A] at e2
  funext m X
  obtain ⟨⟨-, hs⟩, hLow4, -⟩ := e1 X
  obtain ⟨⟨-, hs'⟩, hLow, -⟩ := e2 X
  have hd : (fun k : ℕ => c ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X - c' ((k : ℤ) - ((A + A' : ℕ) : ℤ)) X) = 0 :=
    coeffs_zero_of_qSeries_eq_zero fun τ => by
      simpa [sub_mul] using (hs τ).sub (hs' τ)
  by_cases hm : m < -((A + A' : ℕ) : ℤ)
  · rw [hLow4 m hm, hLow m hm]
  · have := congr_fun hd (m + ((A + A' : ℕ) : ℤ)).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at this
    exact sub_eq_zero.mp this

private theorem matrixFourierTransform_add (f g : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixFourierTransform (fun Y => f Y + g Y) X = matrixFourierTransform f X + matrixFourierTransform g X := by
  simp only [matrixFourierTransform, mul_add, Finset.sum_add_distrib]

private theorem matrixFourierTransform_const_mul (a : ℂ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixFourierTransform (fun Y => a * f Y) X = a * matrixFourierTransform f X := by
  simp only [matrixFourierTransform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => by ring

private theorem zero_has_fourier_expansion :
    HasMatrixLaurentExpansion (p := p) (fun _ _ => 0) 0 (fun _ _ => 0) := fun _ =>
  ⟨⟨mdifferentiable_const, fun τ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem HasMatrixLaurentExpansion.add {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : HasMatrixLaurentExpansion F A c)
    (hG : HasMatrixLaurentExpansion G A d) :
    HasMatrixLaurentExpansion (fun X τ => F X τ + G X τ) A (fun m X => c m X + d m X) := by
  intro X
  obtain ⟨⟨hOneLeF, hNormSq⟩, hB9, hPartition3⟩ := hF X
  obtain ⟨⟨hGOne, hGSq⟩, hGCube, hGFourth⟩ := hG X
  refine ⟨⟨hOneLeF.add hGOne, fun τ => ?_⟩, fun m hm => by simp [hB9 m hm, hGCube m hm],
    fun m hm => by simp [hPartition3 m hm, hGFourth m hm]⟩
  simpa [add_mul, mul_add] using (hNormSq τ).add (hGSq τ)

private theorem HasMatrixLaurentExpansion.add_with_combined_pole_bound {F G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A B : ℕ}
    {c d : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : HasMatrixLaurentExpansion F A c)
    (hG : HasMatrixLaurentExpansion G B d) :
    HasMatrixLaurentExpansion (fun X τ => F X τ + G X τ) (A + B) (fun m X => c m X + d m X) := by
  have hG' := hG.increase_pole_bound A
  rw [Nat.add_comm] at hG'
  exact (hF.increase_pole_bound B).add hG'

private theorem HasMatrixLaurentExpansion.const_mul2 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : HasMatrixLaurentExpansion F A c) (a : ℂ) :
    HasMatrixLaurentExpansion (fun X τ => a * F X τ) A (fun m X => a * c m X) := by
  intro X
  obtain ⟨⟨hOneLeF, hNormSq⟩, hB9, hPartition3⟩ := hF X
  refine ⟨⟨mdifferentiable_const.mul hOneLeF, fun τ => ?_⟩, fun m hm => by simp [hB9 m hm],
    fun m hm => by simp [hPartition3 m hm]⟩
  simpa [mul_assoc, mul_left_comm] using (hNormSq τ).mul_left a

private theorem zero_principal_part_realizable :
    ∃ F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F 0 :=
  ⟨fun _ _ => 0, ⟨⟨⟨0, _, zero_has_fourier_expansion⟩, fun X τ => by simp [matrixFourierTransform]⟩,
    0, 1, _, one_pos, zero_has_fourier_expansion, fun _ _ => ⟨0, by simp⟩⟩,
    0, _, zero_has_fourier_expansion, fun _ _ => by simp⟩

private theorem realizable_principal_part_add {P P' : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P)
    (hP' : ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P') :
    ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F (P + P') := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  obtain ⟨F', ⟨⟨⟨A', c', hc'⟩, hS'⟩, B', d', e', hd', heBound2, heAux13⟩, C', f', hf', hDefectSmall⟩ := hP'
  refine ⟨fun X τ => F X τ + F' X τ, ⟨⟨⟨_, _, hc.add_with_combined_pole_bound hc'⟩, fun X τ => ?_⟩,
    B + B', d * d', _, Nat.mul_pos hd hd', he.add_with_combined_pole_bound heBound2, fun m X => ?_⟩,
    _, _, hf.add_with_combined_pole_bound hf', fun m X => ?_⟩
  · show F X (ModularGroup.S • τ) + F' X (ModularGroup.S • τ) =
      matrixFourierTransform (fun Y => F Y τ + F' Y τ) X
    rw [hS, hS', matrixFourierTransform_add]
  · obtain ⟨z, hz⟩ := hed m X
    obtain ⟨z', hz'⟩ := heAux13 m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
    refine ⟨z * d' + z' * d, ?_⟩
    rw [hz, hz']
    push_cast
    field_simp
  · simp [hfP m X, hDefectSmall m X]

private theorem realizable_principal_part_rat_smul (r : ℚ) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hP : ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P) :
    ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F (r • P) := by
  obtain ⟨F, ⟨⟨⟨A, c, hc⟩, hS⟩, B, d, e, hd, he, hed⟩, C, f, hf, hfP⟩ := hP
  refine ⟨fun X τ => (r : ℂ) * F X τ, ⟨⟨⟨_, _, hc.const_mul2 (r : ℂ)⟩, fun X τ => ?_⟩,
    B, d * r.den, _, Nat.mul_pos hd r.den_pos, he.const_mul2 (r : ℂ), fun m X => ?_⟩,
    _, _, hf.const_mul2 (r : ℂ), fun m X => ?_⟩
  · show (r : ℂ) * F X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => (r : ℂ) * F Y τ) X
    rw [hS, matrixFourierTransform_const_mul]
  · obtain ⟨z, hz⟩ := hed m X
    have h1 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    refine ⟨r.num * z, ?_⟩
    rw [hz, Rat.cast_def]
    push_cast
    field_simp
  · simp [hfP m X]

theorem mem_principal_part_space_iff {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} :
    P ∈ matrixPrincipalPartSpan p ↔ ∃ F, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P := by
  refine ⟨fun hP => ?_, fun hP => Submodule.subset_span hP⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact zero_principal_part_realizable
  | add x y _ _ hx hy => exact realizable_principal_part_add hx hy
  | smul r x _ hx => exact realizable_principal_part_rat_smul r hx

end ArithmeticResults
