/- Reading edition
Specializes polynomials in an extra variable to univariate polynomials, bounds iterated
partial derivatives of bounded polynomials, and derives the finite degree steps property
for lifted growth functions.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open MvPolynomial

namespace Size2

namespace HasFiniteDegreeSteps

open ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates

variable {τ K : Type} [Field K] (y : τ → K)

def specializeToUnivariate4 (P : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ P).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom

theorem eval_specialize_to_univariate3 (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (specializeToUnivariate4 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate4]
  | add p q hp hq => simp_all [specializeToUnivariate4]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate4]

theorem specialize_to_univariate_pderiv_none3 (P : MvPolynomial (Option τ) ℤ) :
    specializeToUnivariate4 y (pderiv none P) = (specializeToUnivariate4 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate4]
  | add p q hp hq => simp_all [specializeToUnivariate4]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate4, Derivation.leibniz] <;> ring

theorem bounded_iterate_pderiv {σ : Type} (i : σ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    ((pderiv i)^[k] P).totalDegree ≤ g ∧ coeffNatAbsSum5 ((pderiv i)^[k] P) ≤ g ^ k * 2 ^ g := by
  induction k with
  | zero => exact ⟨hP.1, by simpa [coeffNatAbsSum5] using hP.2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_pderiv_le _ i).trans ih.1, (coeff_l1_norm_pderiv_le4 _ i).trans ?_⟩
    calc _ ≤ g * (g ^ k * 2 ^ g) := Nat.mul_le_mul ih.1 ih.2
      _ = g ^ (k + 1) * 2 ^ g := by ring

theorem pow_mul_two_pow_le {g k : ℕ} (hk : k ≤ g) : g ^ k * 2 ^ g ≤ 2 ^ (g * g + g) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  calc g ^ k ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left g.lt_two_pow_self.le k
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) hk
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem sq_add_self_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g * g + g ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b =>
    ((Nat.le_self_pow (by omega) b).trans (Nat.pow_le_pow_left (by omega) _)).trans (hG.1.2 b)
  calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

end HasFiniteDegreeSteps

theorem finite_degree_steps_holds : SimpleRelationOfLift := by
  intro G G' hG E g x ⟨H, hHNonneg, hErrorBound, hHx⟩
  set q := HasFiniteDegreeSteps.specializeToUnivariate4 E.y H with hq
  have hinj : Function.Injective (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) :=
    algebraicIndependent_iff_injective_aeval.mp (E.indep.restrictScalars (K := ℚ) Int.cast_injective)
  have hqNeZero : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hHNonneg)
  have hRoot5 : q.IsRoot x := by rw [Polynomial.IsRoot, hq, HasFiniteDegreeSteps.eval_specialize_to_univariate3]; exact hHx
  set m := q.rootMultiplicity x with hmDef
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hqNeZero).mpr hRoot5
  have hNonzero : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hmDef, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hqNeZero)
  have hProductBound3 : m ≤ g := by
    have hmLeDeg : m ≤ q.natDegree := by
      by_contra h
      exact hNonzero (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hmLeDeg.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hErrorBound.1
  have hIterate : ∀ k, HasFiniteDegreeSteps.specializeToUnivariate4 E.y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', HasFiniteDegreeSteps.specialize_to_univariate_pderiv_none3, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := HasFiniteDegreeSteps.bounded_iterate_pderiv none hErrorBound (m - 1)
    have hG' := HasFiniteDegreeSteps.sq_add_self_le_lift hG g
    exact ⟨h1.trans (by omega),
      h2.trans ((HasFiniteDegreeSteps.pow_mul_two_pow_le (by omega)).trans (Nat.pow_le_pow_right (by norm_num) hG'))⟩
  · rw [← HasFiniteDegreeSteps.eval_specialize_to_univariate3, hIterate]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← HasFiniteDegreeSteps.eval_specialize_to_univariate3, hIterate, Nat.succ_eq_add_one, hsucc]
    exact hNonzero

end Size2
end ArithmeticCore.V.Vojta
