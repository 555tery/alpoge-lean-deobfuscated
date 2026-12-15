/- Reading edition
Represents support filtration steps using stacked sections, polynomial multiplication and
evaluation matrices, and bounds their entries in terms of point coordinates, height and
total radius.
-/

module

public import P.Auxiliary.I.IntegralJetMatricesAndFiltrationDegrees
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open LocalModels SubmoduleModel.Sub
variable {k : ℕ}

def stackedShiftMatrix (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => multMatrix (X ^ (p.2 : ℕ)) e e' r p.1

def integralProductPolynomial (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
    ∏ v, linearForm (mappedLift v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem map_stack_eq_iSup_map {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((SubmoduleModel.Sub.stack S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : act2 M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, act2 M.W (t j) fun i => x (i, j) := by
      funext r
      simp [arithmeticAction_apply, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, mem_pi2.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (coordinateMatrix K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, coordinateMatrix]
    rw [block, ← SubmoduleModel.Sub.map_map2]
    exact SubmoduleModel.Sub.map_mono2 _ (map_coordinate_le_stack S j)

variable (D : Data2 M k) {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem shiftSpan_eq_map_stack (e e' : ℕ) :
    D.product_le_shiftSpan e e' = (SubmoduleModel.Sub.stack fun _ : Fin (e' - e + 1) =>
        D.product_le_sections e).map (intMatrixCast K (stackedShiftMatrix e e')) := by
  rw [Data2.product_le_shiftSpan, ← map_stack_eq_iSup_map]
  congr 1
  ext r p
  simpa [stackedShiftMatrix] using (congrFun₂ (map_multMatrix (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem intMatrixCast_product_multMatrix (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v)) (e e' : ℕ) :
    intMatrixCast K (multMatrix (integralProductPolynomial mappedLift D.R) e e') = multMatrix D.productPolynomial_mul e e' := by
  refine (map_multMatrix (Int.castRingHom K) _ e e').trans (congrArg (multMatrix · e e') ?_)
  simp [integralProductPolynomial, Data2.productPolynomial_mul, linearForm, hg, Polynomial.map_prod]

theorem supportFiltration_step_eq_matrix_image [Infinite K] (hg : ∀ v, D.g v = intMatrixCast K (mappedLift v))
    {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.degree2) :
    (D.supportFiltration.eval2 (p.1, p.2)).step (D.degree2 - j) =
      (((SubmoduleModel.Sub.stack fun _ => D.product_le_sections (j + 1)).map (intMatrixCast K (stackedShiftMatrix (j +
          1) (j + 1 + 2 * D.degree2)))).comap2
        (intMatrixCast K (multMatrix (integralProductPolynomial mappedLift D.R) (j + 1) (j + 1 + 2 *
            D.degree2)))).map (intMatrixCast K (evalRow p (j + 1))) := by
  have idx : D.stepIndex (D.degree2 - j) = j + 1 := by
    rw [Data2.stepIndex, show (D.degree2 - j : ℝ) = ((D.degree2 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.supportFiltration_eval_step, idx, D.eval_generatedFamily_eq_diagonal _ hp, Data2.product_le_saturatedFamily,
      min_eq_left (by omega), ← shiftSpan_eq_map_stack, intMatrixCast_product_multMatrix D hg]
  exact congrArg (SubmoduleModel.Sub.map · _) (map_evalRow (Int.castRingHom K) p _).symm
end Field

theorem stackedShiftMatrix_entries_le_one (e e' : ℕ) : entriesBoundedBy (intMatrixCast ℚ (stackedShiftMatrix e e')) 1 := by
  intro r p
  simp only [stackedShiftMatrix, multMatrix, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem evalRow_entries_bound (p : ℤ × ℤ) (j : ℕ) :
    entriesBoundedBy (intMatrixCast ℚ (evalRow p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (evalRow p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [evalRow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : ArithmeticModel} (E : ArithmeticModel.IntegralSupportData A k)

theorem integralProductPolynomial_coeff_bound (i : ℕ) : |(integralProductPolynomial E.mappedLift E.R).coeff i| ≤
    (2 * E.H) ^ (2 * E.degree2) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, linearForm (E.mappedLift v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s hWitness ih =>
      intro i
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness, mul_comm, mul_add, add_comm, pow_add]
      exact SupportReduction.abs_coeff_mul_linear_pow_le ih (SupportReduction.abs_matrix_entry_le_height E v 0 0)
          (SupportReduction.abs_matrix_entry_le_height E v 0 1) _ i
  exact part Finset.univ i

theorem product_multMatrix_entries_bound (e e' : ℕ) :
    entriesBoundedBy (intMatrixCast ℚ (multMatrix (integralProductPolynomial E.mappedLift E.R) e e')) ((2 * E.H) ^ (2 * E.degree2)) := by
  intro r i
  have int : |multMatrix (integralProductPolynomial E.mappedLift E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.degree2) := by
    rw [multMatrix, coeff_mul_X_pow']
    split_ifs
    · exact integralProductPolynomial_coeff_bound E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end PrimeDefects2
end AuxiliaryTheory
