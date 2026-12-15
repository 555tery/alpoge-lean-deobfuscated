/- Reading edition
Shows that kernel intersections and images behave well under matrix products and expresses
τ as a prime-weighted sum of local defects. Deduces the cocycle identity for volume from
multiplicativity of the local defects.
-/

import P.NumberFields.M.MatrixVolumeAndLocalDefectAxiomsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace VolumeMul

variable {A : LocalExpansionData} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem castMatrix_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) = intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem kernel_kernel_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F t) (⊥ : A.M.Sub κ) := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq]

theorem map_inf_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)).map (intMatrixCast A.F t) =
      S.map (intMatrixCast A.F t) ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F s) (⊥ : A.M.Sub μ) := by
  rw [castMatrix_mul, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]

theorem map_mul2 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F (s * t)) = (S.map (intMatrixCast A.F t)).map (intMatrixCast A.F s) := by
  rw [castMatrix_mul, SubmoduleModel.Sub.map_map2]

theorem tau_eq_toReal {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.globalMapDefect t S ≠ ∞) :
    A.B.tau2 t S = (A.B.globalMapDefect t S).toReal := by
  rw [ArithmeticModel2.globalMapDefect, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), ArithmeticModel2.tau2]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem tau_add_eq_primeLogSum_toReal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toEquivariantModel.Generated S) (hS' : A.B.toEquivariantModel.Generated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.tau2 t S + A.B.tau2 t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.localMapDefect ℓ t S + A.B.localMapDefect ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [tau_eq_toReal h, tau_eq_toReal h', ← ENNReal.toReal_add h h', ArithmeticModel2.globalMapDefect, ArithmeticModel2.globalMapDefect,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem tau_mul_add_tau_kernel (mul : LocalDefectMul) {S : A.M.Sub ι} (hS : A.B.toEquivariantModel.Generated S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.tau2 (s * t) S + A.B.tau2 t (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tau2 s (S.map (intMatrixCast A.F t)) + A.B.tau2 t S := by
  have hK : A.B.toEquivariantModel.Generated (S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    SubmoduleModel.Generated.inf hS (SubmoduleModel.Generated.comap _ (SubmoduleModel.Generated.bot μ))
  rw [tau_add_eq_primeLogSum_toReal hS hK, tau_add_eq_primeLogSum_toReal (SubmoduleModel.Generated.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end VolumeMul

theorem volume_mul_of_local_mul (mul : LocalDefectMul) : VolumeMul := by
  intro A ι κ μ _ _ _ s t S hS
  have := VolumeMul.tau_mul_add_tau_kernel mul hS s t
  simp only [mapDegreeDefect2, VolumeMul.kernel_kernel_mul, VolumeMul.map_inf_ker_mul, VolumeMul.map_mul2]
  linarith

end ArithmeticCore.NumberFields.BoxEstimates.Lengths.ClosureAxioms
