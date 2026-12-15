/- Reading edition
Shows that the unipotent matrix [[1,s],[0,1]] is inverted by s ↦ −s, that its symmetric
powers act injectively and have log-house entries at most e(log 2 + log house s). These
give a lower bound on image degrees.
-/

import P.NumberFields.M.MatrixAndSectionDegreeEstimatesPart2
import P.Auxiliary.S.SymmetricPowersAndProjectiveCharts
import P.Auxiliary.S.SymmetricPowerJetAndSectionSpaces

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace SymPowTranslationDegreeBound

variable {F : Type} [Field F] [NumberField F]

theorem translation_mul_neg_eq_one {R : Type} [CommRing R] (s : R) : shearMatrix4 s * shearMatrix4 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix4, Matrix.mul_apply, Fin.sum_univ_two]

theorem sym_pow_translation_mul_vec_injective {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (symPowMatrix (shearMatrix4 s) e).mulVec := by
  have h : symPowMatrix (shearMatrix4 (-s)) e * symPowMatrix (shearMatrix4 s) e = 1 := by
    rw [← symPowMatrix_mul, translation_mul_neg_eq_one, symPowMatrix_one]
  intro v w hvw
  have := congrArg (symPowMatrix (shearMatrix4 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem house_pow_mul_nat_mul_one_pow_le (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem log_house_sym_pow_translation_le (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    logHouse (symPowMatrix (shearMatrix4 s) e k i) ≤ e * (Real.log 2 + logHouse s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hCoeffEq : symPowMatrix (shearMatrix4 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    FourPointHeights.symPowMatrix_triangular_apply s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have hHousePowLe : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((symPowMatrix (shearMatrix4 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [hCoeffEq]
    refine (house_pow_mul_nat_mul_one_pow_le s _ _ _).trans ?_
    exact mul_le_mul hch hHousePowLe (pow_nonneg (house_nonneg _) _) (by positivity)
  have hLogLe := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hLogLe
  unfold logHouse
  rw [← hm]
  linarith

end SymPowTranslationDegreeBound

theorem sym_pow_translation_degree_bound : SymPowTranslationDegreeBound := by
  intro A s e S hS
  have h := A.dg.injBound (symPowMatrix (shearMatrix4 s) e) S (e * (Real.log 2 + logHouse s)) hS
    (SymPowTranslationDegreeBound.sym_pow_translation_mul_vec_injective s e) (SymPowTranslationDegreeBound.log_house_sym_pow_translation_le s e)
  rwa [Fintype.card_fin] at h

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
