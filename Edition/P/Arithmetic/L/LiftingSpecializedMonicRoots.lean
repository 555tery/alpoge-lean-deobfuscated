/- Reading edition
Proves by degree that every complex root of a specialized monic polynomial lifts to a root
in the integral closure with the prescribed image.
-/

module
public import P.Arithmetic.I.IntegralSizeAndDerivationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open Polynomial

theorem exists_root_lift_of_monic2 (s : ℕ) (χ : IntegralFunctionRing s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (IntegralFunctionRing s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q hIndexWeightEq hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq hIndexWeightEq, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q hIndexWeightEq hq hc
    set ι := algebraMap (IntegralFunctionRing s) (FunctionFieldAlgebraicClosure s)
    have hDegBound : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, hIndexWeightEq]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have hAnalyticAux : IsIntegral (IntegralFunctionRing s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have hzStep : IsIntegral (IntegerPolynomialRing s) z := isIntegral_trans z hAnalyticAux
    let y₁ : IntegralFunctionRing s := ⟨z, hzStep⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have hDegreeAux : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), hIndexWeightEq, Polynomial.natDegree_X_sub_C]
      omega
    have hMapEq12 : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, hMapEq12] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ hDegreeAux hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem polynomial_root_lifting : PolynomialRootLifting := fun s q χ c hq hc =>
  exists_root_lift_of_monic2 s χ c q.natDegree q rfl hq hc

end ArithmeticCore.UniformSelection.PolyNorms
