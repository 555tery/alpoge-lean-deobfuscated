/- Reading edition
Defines triangular matrices of jet coefficients for homogeneous polynomials and uses
divisibility by powers of a linear form to bound the image in a block product.
-/

module

public import P.PrimeCoordinates.T.TernarySymmetricPowerCodimension
public import P.PrimeCoordinates.C.CodimensionAndIntersectionDefects
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ProjectivePlane
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {n : ℕ}

def jets (H : Matrix (Fin 3) (Fin 3) K) : TernaryPolynomial K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun r => C (C (H r 2)) + X * C (C (H r 0) * X + C (H r 1))

theorem jets_linear_form (H : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : jets H (ratio_scalar_descends l) =
    C (C (Matrix.vecMul l H 2)) + X * C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1)) := by
  simp only [jets, ratio_scalar_descends, Matrix.vecMul, dotProduct, Fin.sum_univ_three, map_add, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem natDegree_jets_coeff_le (H : Matrix (Fin 3) (Fin 3) K) (F : TernaryPolynomial K) (d : ℕ) :
    ((jets H F).coeff d).natDegree ≤ d := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [jets, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeff_C]
    split_ifs <;> simp
  | add F G hF hG =>
    rw [map_add, coeff_add]
    exact natDegree_add_le_of_degree_le (hF d) (hG d)
  | mul_X F r hF =>
    rw [map_mul, jets, MvPolynomial.aeval_X, ← jets, mul_add, coeff_add, coeff_mul_C, mul_left_comm]
    refine natDegree_add_le_of_degree_le ((natDegree_mul_C_le _ _).trans (hF d)) ?_
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, coeff_mul_C]
      exact natDegree_mul_le.trans (add_le_add (hF d) natDegree_linear_le)

abbrev JetCoeffIndex (q : ℕ) : Type := Σ d : Fin q, Fin (d + 1)
def jetCoeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) (f : ι → TernaryPolynomial K) :
    Matrix (JetCoeffIndex q) ι K := fun a j =>
  ((jets H (f j)).coeff a.1).coeff a.2
def monomialJetMatrix (H : Matrix (Fin 3) (Fin 3) K) (q n : ℕ) : Matrix (JetCoeffIndex q) (WittMultiIndex n) K :=
    jetCoeffMatrix H q fun m => degree_le_of_bounded_shear K m.1

theorem monomialJetMatrix_mul_coeffMatrix {ι : Type} (H : Matrix (Fin 3) (Fin 3) K) (q : ℕ) {f : ι → TernaryPolynomial K}
    (hf : ∀ j, (f j).IsHomogeneous n) : monomialJetMatrix H q n * coefficientMatrix f n = jetCoeffMatrix H q f := by
  ext a j
  exact sum_linearMap_monomial_coeff (lcoeff K a.2 ∘ₗ (lcoeff K[X] a.1).restrictScalars K ∘ₗ (jets H).toLinearMap) (hf j)

def blockOfSubmodules (q : ℕ) (A : ∀ e, M.Sub (Fin e)) : M.Sub (JetCoeffIndex q) :=
  PolynomialTruncation.blockProduct (fun (d : Fin q) (i : Fin (d + 1)) => (⟨d, i⟩ : JetCoeffIndex q)) fun d => A (d + 1)

theorem mem_jet_blocks_iff {q : ℕ} {A : ∀ e, M.Sub (Fin e)} {x} :
    x ∈ (blockOfSubmodules q A).1 ↔ ∀ d : Fin q, (fun i => x ⟨d, i⟩) ∈ (A (d + 1)).1 := PolynomialTruncation.mem_blockProduct _

theorem jet_blocks_value_eq_sum (q : ℕ) (A : ∀ e, M.Sub (Fin e)) :
    codim2 (blockOfSubmodules q A) = ∑ d ∈ Finset.range q, codim2 (A (d + 1)) := by
  rw [blockOfSubmodules, codim_block_product Function.bijective_id, Finset.sum_range fun d => codim2 (A (d + 1))]

theorem iInf_jet_blocks {V : Type} [Fintype V] (q : ℕ) (A : V → ∀ e, M.Sub (Fin e)) :
    ⨅ v, blockOfSubmodules q (A v) = blockOfSubmodules q fun e => ⨅ v, A v e :=
  ext2 fun _ => by simp only [PolynomialTruncation.mem_iInf_iff, mem_jet_blocks_iff]; exact forall_comm

theorem jets_coeff_linear_pow_factor {H : Matrix (Fin 3) (Fin 3) K} {l : Fin 3 → K} {g : Matrix (Fin 2) (Fin 2) K} {c : K}
    (hl : Matrix.vecMul l H = ![c * g 0 0, c * g 0 1, 0]) (j : ℕ) (F : TernaryPolynomial K) (d : ℕ) :
    ∃ f : K[X], f.degree < (d + 1 - j : ℕ) ∧ (jets H (ratio_scalar_descends l ^ j * F)).coeff d = linearForm g 0 ^ j * f := by
  have e : jets H (ratio_scalar_descends l) = C (linearForm g 0) * C (C c) * X := by
    simp only [jets_linear_form, hl, linearForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
      map_zero]
    ring
  rw [map_mul, _root_.map_pow, e, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow, mul_assoc, mul_assoc, coeff_C_mul,
    coeff_C_mul, coeff_X_pow_mul']
  refine ⟨_, ?_, rfl⟩
  split_ifs with h
  · have := (natDegree_C_mul_le (c ^ j) _).trans (natDegree_jets_coeff_le H F (d - j))
    exact PolynomialAction.degree_lt_of_natDegree_lt (by omega)
  · rw [mul_zero]
    exact WithBot.bot_lt_coe _

theorem map_monomialJetMatrix_le_jet_blocks {H g : Matrix (Fin 3) (Fin 3) K} {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K}
    (hl : Matrix.vecMul (g 0) H = ![c * g' 0 0, c * g' 0 1, 0]) (z : M.F) (R q n : ℕ) :
    (transformedStepSubmodule g z R n).map (monomialJetMatrix H q n) ≤ blockOfSubmodules q
        (PolynomialAction.transformedFamily g' fun j => z.step (R - j)) := by
  rw [transformedStepSubmodule, SubmoduleModel.Sub.map_map2, symPow_eq_coefficientMatrix,
      monomialJetMatrix_mul_coeffMatrix H q (rowFormProduct_homogeneous g)]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_jet_blocks_iff.2 fun d => ?_
  have e : (fun i => act2 M.W (jetCoeffMatrix H q fun m : WittMultiIndex n => rowFormProduct g m.1) x ⟨d, i⟩) =
      ∑ m : WittMultiIndex n, PolynomialAction.mul_vec_eq_of_cm_fixed_torsion (d + 1)
          ((jets H (rowFormProduct g m.1)).coeff d) (x m) := by
    funext i
    rw [arithmeticAction_apply, Finset.sum_apply]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun m _ => ?_
  obtain ⟨f, hf, e⟩ := jets_coeff_linear_pow_factor hl (m.1 0) (ratio_scalar_descends (g 1) ^ m.1 1 *
      ratio_scalar_descends (g 2) ^ m.1 2) d
  rw [rowFormProduct, Fin.prod_univ_three, mul_assoc, e]
  refine PolynomialAction.linear_form_pow_mul_mem hg' _ (fun r hr => z.anti ?_ ((mem_sigmaTensor_iff _ _).1 hx m)) hf
  exact sub_le_sub_left (Nat.cast_le.2 hr) _

end ProjectivePlane
end AuxiliaryTheory.PrimeCoordinates
