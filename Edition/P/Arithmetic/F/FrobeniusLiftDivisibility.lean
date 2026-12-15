/- Reading edition
Shows that evaluating suitable Witt polynomials at Frobenius-lifted coordinates is
divisible by powers of the Frobenius lift of a variable, with the exponent controlled by
the polynomial filtration level.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.Gadget
open ArithmeticCore.Gadget.MonicPolynomialData (lowWeightTaylorSum)

namespace RootConstraintExpansion

abbrev constDepthSucc (ι : Type) (m : ℕ) : ι → ℕ := fun _ => m + 1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem ev_moving_coordinates (θ : WittVector p K) (e : ℕ) (y : ι) (L U : WittVector p (CoordPolynomial K (constDepthSucc ι m)))
    (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (constDepthSucc ι m) K y, U] (ev K (constantDepth 2 (m + 1)) (wittShear p K m θ e) Q) =
      ev K (constantDepth 2 (m + 1)) ![L, WittVector.map C θ * L + wittVariables p (constDepthSucc ι m) K y ^ e * U] Q := by
  set φ := ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (constDepthSucc ι m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m))
      (wittVariables p (constantDepth 3 (m + 1)) K l)) = WittVector.truncate (m + 1) (![L, wittVariables p (constDepthSucc ι m) K y, U] l) :=
    fun l => truncate_map_ev_genericWitt (dep := constantDepth 3 (m + 1)) _ l
  have hC : WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [wittShear, CoordinateFamily.map] using h 0
  · have h0 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m))
        (wittVariables p (constantDepth 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m))
        (wittVariables p (constantDepth 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (wittVariables p (constDepthSucc ι m) K y) := h 1
    have h2 : WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m))
        (wittVariables p (constantDepth 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial K (constDepthSucc ι m))
        (WittVector.map C θ * wittVariables p (constantDepth 3 (m + 1)) K 0 +
          wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + wittVariables p (constDepthSucc ι m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem frobenius_pow_dvd_eval_of_mem (y : ι) (L U : WittVector p (CoordPolynomial K (constDepthSucc ι m))) {N : ℕ} {s : ℝ}
    {Q : CoordPolynomial K (constantDepth 3 (m + 1))} (hQ : Q ∈ supportLowerBound p K m s) (hs : (N : ℝ) ≤ s) :
    wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N ∣ ev K (constantDepth 3 (m + 1)) ![L, wittVariables p (constDepthSucc ι m) K y, U] Q := by
  have hb : wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N = (wittVariables p (constDepthSucc ι m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [wittFrobeniusSubstitution, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (parameterCoord m) := by
    have h : s ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (parameterCoord m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (parameterCoord m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v => ((![L, wittVariables p (constDepthSucc ι m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

theorem exists_factor_frobenius_pow (θ : WittVector p K) (e : ℕ) (g : ℝ) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (y : ι)
    (L U : WittVector p (CoordPolynomial K (constDepthSucc ι m))) (E' : CoordinateFamily p (Fin 2) (CoordPolynomial K (constDepthSucc ι m))) (N : ℕ)
    (hP : P ∈ movingDerivativeSupportSpace p K m θ e g) (hN : (N : ℝ) ≤ g - (e + m + 1)) :
    ∃ R, lowWeightTaylorSum p K m P ![L, WittVector.map C θ * L + wittVariables p (constDepthSucc ι m) K y ^ e * U] E' =
      wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N * R := by
  have key : ∀ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
      ∃ R : CoordPolynomial K (constDepthSucc ι m), ev K (constantDepth 2 (m + 1))
        ![L, WittVector.map C θ * L + wittVariables p (constDepthSucc ι m) K y ^ e * U] (D p K I P) =
          wittFrobeniusSubstitution p (constDepthSucc ι m) K (X y) ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (p := p) (fun _ => zero_le_one) I
    have hQ : ev K _ (wittShear p K m θ e) (D p K I P) ∈ supportLowerBound p K m (g - (e + m + 1) * indexWeight p 1 I) :=
      (Submodule.mem_iInf _).1 hP I
    have hN' : (N : ℝ) ≤ g - (e + m + 1) * indexWeight p 1 I := by
      have : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (e + m + 1) := by
        have : (0 : ℝ) ≤ e + m + 1 := by positivity
        nlinarith
      linarith
    obtain ⟨R, hR⟩ := frobenius_pow_dvd_eval_of_mem y L U hQ hN'
    exact ⟨R, by rw [← ev_moving_coordinates, hR]⟩
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1),
    (if hI : I ∈ (wittAdditionPullback p (constantDepth 2 (m + 1)) K P).support.filter (fun I => indexWeight p 1 I < 1) then R I hI else 0) *
      ev K (constantDepth 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [lowWeightTaylorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end RootConstraintExpansion
end ArithmeticCore.Flat.One
