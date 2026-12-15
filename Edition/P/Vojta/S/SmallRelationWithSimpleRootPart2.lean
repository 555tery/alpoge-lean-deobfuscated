/- Reading edition
Specializes all but one variable and iterates differentiation to obtain a vanishing
relation with nonzero distinguished derivative and controlled partial derivatives.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates

namespace SmallSimpleRelation

variable {σ K : Type} [Field K] (y : σ → K)

def specializeToUnivariate (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

theorem eval_specialize_to_univariate (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (specializeToUnivariate y P).eval x = aeval (fun o : Option σ ↦ o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate]
  | add p q hp hq => simp_all [specializeToUnivariate]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate]

theorem specialize_pderiv_none (P : MvPolynomial (Option σ) ℤ) :
    specializeToUnivariate y (pderiv none P) = (specializeToUnivariate y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate]
  | add p q hp hq => simp_all [specializeToUnivariate]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate, Derivation.leibniz] <;> ring

theorem specialize_iterate_pderiv_none (P : MvPolynomial (Option σ) ℤ) (k : ℕ) :
    specializeToUnivariate y ((pderiv none)^[k] P) = Polynomial.derivative^[k] (specializeToUnivariate y P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_pderiv_none, ih]

theorem iterate_pderiv_degree_and_coeff_l1_norm_le {τ : Type} (i : τ) (P : MvPolynomial τ ℤ) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ P.totalDegree ∧
      coeffNatAbsSum5 ((pderiv i)^[k] P) ≤ P.totalDegree ^ k * coeffNatAbsSum5 P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_pderiv_le _ i).trans ih.1, (coeff_l1_norm_pderiv_le4 _ i).trans ?_⟩
    calc _ ≤ P.totalDegree * (P.totalDegree ^ k * coeffNatAbsSum5 P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (k + 1) * coeffNatAbsSum5 P := by ring

theorem pow_mul_pow_le_pow_sq {X c k : ℕ} (hX : 2 ≤ X) (hc : 1 ≤ c) (hk : k ≤ c) :
    c ^ k * X ^ c ≤ X ^ (c * c) := by
  have h1 : c ≤ X ^ (c - 1) :=
    calc c ≤ 2 ^ (c - 1) := by
          have := Nat.lt_two_pow_self (n := c - 1)
          omega
      _ ≤ X ^ (c - 1) := Nat.pow_le_pow_left hX _
  have h2 : c * c = (c - 1) * c + c := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc c ^ k * X ^ c ≤ (X ^ (c - 1)) ^ c * X ^ c := by
        refine Nat.mul_le_mul_right _ ?_
        calc c ^ k ≤ c ^ c := Nat.pow_le_pow_right hc hk
          _ ≤ (X ^ (c - 1)) ^ c := Nat.pow_le_pow_left h1 c
    _ = X ^ (c * c) := by rw [← pow_mul, ← pow_add, h2]

theorem size_succ_eq_mul_self (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

end SmallSimpleRelation

open SmallSimpleRelation in
theorem exists_small_simple_relation : SmallSimpleRelation := by
  intro X L s K _ _ T f hT hX ⟨P, hP0, ⟨hPFst, hPSnd⟩, hPf⟩
  set c := size L with hc
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set q := specializeToUnivariate T P with hq
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.mp (hT.restrictScalars (K := ℚ) Int.cast_injective)
  have hQNeZero : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP0)
  have hQRoot : q.IsRoot f := by rw [Polynomial.IsRoot, hq, eval_specialize_to_univariate]; exact hPf
  set m := q.rootMultiplicity f with hmDef
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hQNeZero).mpr hQRoot
  have hDerivEvalNe : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hmDef, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hQNeZero)
  have hMLeC : m ≤ c := by
    have hmLeDeg : m ≤ q.natDegree := by
      by_contra h
      exact hDerivEvalNe (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hmLeDeg.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hPFst
  have hSizeSucc : size (L + 1) = c * c := size_succ_eq_mul_self L
  have hcc : c ≤ c * c := Nat.le_mul_of_pos_left c hc1
  have hbound : ∀ k ≤ c, Small2 X (size (L + 1)) ((pderiv none)^[k] P) := by
    intro k hk
    obtain ⟨h1, h2⟩ := iterate_pderiv_degree_and_coeff_l1_norm_le none P k
    refine ⟨by omega, h2.trans ?_⟩
    rw [hSizeSucc]
    calc P.totalDegree ^ k * coeffNatAbsSum5 P ≤ c ^ k * X ^ c :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hPFst k) hPSnd
      _ ≤ X ^ (c * c) := pow_mul_pow_le_pow_sq hX hc1 hk
  refine ⟨(pderiv none)^[m - 1] P, hbound (m - 1) (by omega), fun o ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterate_pderiv_degree_and_coeff_l1_norm_le none P (m - 1)
    refine ⟨(total_degree_pderiv_le _ o).trans (by omega), (coeff_l1_norm_pderiv_le4 _ o).trans ?_⟩
    rw [hSizeSucc]
    calc _ ≤ c * (P.totalDegree ^ (m - 1) * coeffNatAbsSum5 P) := Nat.mul_le_mul (h1.trans hPFst) h2
      _ ≤ c * (c ^ (m - 1) * X ^ c) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hPFst _) hPSnd)
      _ = c ^ m * X ^ c := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
          rw [hd, Nat.add_sub_cancel]
          ring
      _ ≤ X ^ (c * c) := pow_mul_pow_le_pow_sq hX hc1 hMLeC
  · rw [← eval_specialize_to_univariate, specialize_iterate_pderiv_none]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by rw [← hq, ← hmDef]; omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← eval_specialize_to_univariate,
      specialize_iterate_pderiv_none, Nat.succ_eq_add_one,   hsucc]
    exact hDerivEvalNe

end ArithmeticCore.V.AtlasAssembly
