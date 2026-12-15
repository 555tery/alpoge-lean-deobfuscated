/- Reading edition
Shows that adjugation and two-sided multiplication with determinant product one preserve
the matrix Fourier transform, coefficient support conditions and bounded denominator
properties.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma trace_adjugate_pairing_mul_left_right (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing (a * X * b) (a * Y * b) = a.det * b.det * traceAdjugatePairing X Y := by
  simp only [traceAdjugatePairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_mul_left_right (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma trace_adjugate_pairing_adjugates (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing X.adjugate Y.adjugate = traceAdjugatePairing X Y := by
  simp only [traceAdjugatePairing, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_adjugate_fin_two (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma adjugate_involutive_fin_two : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma bijective_mul_left_right_gl (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b :
        Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ :
      GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ :
      GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem HasMatrixLaurentExpansion.comp_left_right_mul_of_det_mul_eq_one {F : Matrix (Fin 2) (Fin 2) (ZMod p) →
    ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : HasMatrixLaurentExpansion F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    HasMatrixLaurentExpansion (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2)
        (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2)
        (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_mul_left_right, hab, one_mul]

private lemma matrix_fourier_mul_left_right (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X :
        Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixFourierTransform f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) =
        matrixFourierTransform (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2)
        (Fin 2) (ZMod p)))) X := by
  unfold matrixFourierTransform
  congr 1
  refine (Fintype.sum_bijective _ (bijective_mul_left_right_gl a b) _ _ fun Y => ?_).symm
  rw [trace_adjugate_pairing_mul_left_right, hab, one_mul]

private lemma matrix_fourier_adjugate (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixFourierTransform f X.adjugate = matrixFourierTransform (fun Y => f Y.adjugate) X := by
  unfold matrixFourierTransform
  congr 1
  refine (Fintype.sum_bijective _ adjugate_involutive_fin_two.bijective _ _ fun Y => ?_).symm
  rw [trace_adjugate_pairing_adjugates]

theorem IsBoundedDenominatorMatrixForm.comp_left_right_mul_of_det_mul_eq_one {F : Matrix (Fin 2) (Fin 2) (ZMod p) →
    ℍ → ℂ} (hF : IsBoundedDenominatorMatrixForm F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    IsBoundedDenominatorMatrixForm (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.comp_left_right_mul_of_det_mul_eq_one a b hab⟩, fun X τ => ?_⟩, A', d, _, hd,
      hc'.comp_left_right_mul_of_det_mul_eq_one a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_fourier_mul_left_right (fun Y => F Y τ) a b hab X)

theorem HasMatrixLaurentExpansion.precomp_adjugate {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ →
    Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : HasMatrixLaurentExpansion F A c) :
    HasMatrixLaurentExpansion (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_adjugate_fin_two]

theorem IsBoundedDenominatorMatrixForm.precomp_adjugate {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ →
    ℂ} (hF : IsBoundedDenominatorMatrixForm F) :
    IsBoundedDenominatorMatrixForm (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.precomp_adjugate⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.precomp_adjugate,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_fourier_adjugate (fun Y => F Y τ) X)

end ArithmeticResults
