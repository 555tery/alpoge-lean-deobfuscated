/- Reading edition
Combines arithmetic and derivation size hypotheses to bound logarithmic derivatives and
Jacobian determinants and derives supporting growth iteration and exponential estimates.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.S.SpecializationBoundMonotonicity
import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors
import P.Vojta.A.AlgebraicSizeTransferAndLinearSystems
import P.Arithmetic.S.SpecializedLogJacobianFactorization

noncomputable section

namespace ArithmeticCore.TangentBounds.LocalRowLiftBound

open StatementData Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open Fintype (card)

variable {G : ℕ → ℕ} {X : GaussianRayAgreement} (A : AbsoluteFrame X)

theorem alg_of_size_log_derivative2 (hMAux8 : Size2.ArithmeticSizeBounds G) (hD : Size2.DerivationSizeBound G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : AlgOfSize2 (g + 2) X.y x) :
    AlgOfSize2 (G (G (g + 2))) X.y (A.shiftDerivation r x / x) := by
  let E := HeightBoundAssembly.GaussianRayAgreement.toIndependentParameterField3 X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hFrameCond : E.StructuralData (g + 2) fun i => A.shiftDerivation r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change AlgOfSize2 (g + 2) X.y (A.shiftDerivation r (X.y i))
    rw [shiftDerivation_y]
    split_ifs
    · exact HeightBoundAssembly.alg_of_size_mono2 (Compatibility.TowerPlaceSumComparison.alg_of_size_one X.y) (by omega)
    · exact Size2.BoundedLinearSystemSolution.alg_of_size_zero X.y (by omega)
  have hd : AlgOfSize2 (G (g + 2)) X.y (A.shiftDerivation r x) := hD E (g + 2) (A.shiftDerivation r) x hFrameCond hx
  have hi : AlgOfSize2 (G (g + 2)) X.y x⁻¹ := (hMAux8 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hMAux8 E (G (g + 2)) _ _ hd hi).2.1

theorem alg_of_size_shift_derivation_determinant (hG : Good G) (hMAux8 : Size2.ArithmeticSizeBounds G) (hD : Size2.DerivationSizeBound G) (hR : Size2.QuotientClosure G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, AlgOfSize2 (g + 2) X.y (u i)) :
    AlgOfSize2 (G (G (G (g + 2)))) X.y (logJacobianDet (fun a => A.shiftDerivation (σ a)) u) := by
  let E := HeightBoundAssembly.GaussianRayAgreement.toIndependentParameterField3 X hy
  unfold logJacobianDet
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => alg_of_size_log_derivative2 A hMAux8 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.le_growth_iterate 2 (g + 2)))

theorem jacobian_size_le_sixth_iterate (hG : Good G) {g combinedGeneratorSystem n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : combinedGeneratorSystem ≤ g) :
    G (G (G (g + 2))) + combinedGeneratorSystem + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.iterate_growth_le_tower le_rfl (hG.add_two_le_growth g)
  have hFirst : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : combinedGeneratorSystem ≤ G^[4] g := hmn.trans (hG.le_growth_iterate 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have e3 : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hEstimate12 : G^[1] g ≤ G^[4] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
    have hRelBound : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (e3.trans (hRelBound.trans hEstimate12))
  exact hG.val_add_le (hG.up (hG.val_add_le hFirst h2) le_rfl) (hG.up h3 (by norm_num))

theorem mul_exp_le_exp_div (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have hMBound : (0 : ℝ) < M := by exact_mod_cast hM
  have hNBound : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log hMBound, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg hMBound.le hNBound
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr hMBound.le
  have e3 : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hMBound
  have hEstimate12 : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have hRelBound : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := hRelBound
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right hEstimate12 (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end ArithmeticCore.TangentBounds.LocalRowLiftBound
