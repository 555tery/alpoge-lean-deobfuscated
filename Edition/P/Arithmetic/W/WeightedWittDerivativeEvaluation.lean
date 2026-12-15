/- Reading edition
Derives evaluation formulas for weighted homogenization and its second-variable
derivative, then establishes the corresponding Witt derivative and nonvanishing
conditions.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WittLiftEvaluationAndDerivation

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial
open D (hInitialBound3 renameToZerothCoordinates twistedDerivation LaurentPoly evalBivariate8)

namespace PolynomialIdentities

variable {K : Type} [Field K]

theorem isWeightedHomogeneous_embedZero {ω : Fin 3 → ℕ} {p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (ω j : ℤ)) e) :
    (renameToZerothCoordinates K h).IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) e :=
  D.isWeightedHomogeneous_rename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [level2])

theorem weighted_exponent_le_of_mem_coeff_support {a N : ℕ} {G : K[X][X]} (hG : LaurentPoly a (a * N) G) {i j : ℕ}
    (hj : j ∈ (G.coeff i).support) : j + a * i ≤ a * N := by
  have hc : G.coeff i ≠ 0 := by
    intro h
    simp [h] at hj
  have h1 := hG i hc
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by exact_mod_cast h1
  omega

theorem weightedHomogenize_isWeightedHomogeneous2 {a N : ℕ} {G : K[X][X]} (hG : LaurentPoly a (a * N) G) :
    (weightedHomogenize a N G).IsWeightedHomogeneous (homogenizationWeights a N) (2 * N * (a * N)) := by
  rw [weightedHomogenize, Polynomial.sum_def]
  refine D.weighted_homogeneous_sum _ _ fun i _ => ?_
  rw [Polynomial.sum_def]
  refine D.weighted_homogeneous_sum _ _ fun j hj => ?_
  have hle := weighted_exponent_le_of_mem_coeff_support hG hj
  have h := (((MvPolynomial.isWeightedHomogeneous_C (homogenizationWeights a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (homogenizationWeights a N) 0).pow j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (homogenizationWeights a N) 1).pow i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (homogenizationWeights a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hs : a * N - a * i - j = r := by omega
  rw [hs, hr]
  simp only [homogenizationWeights, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_add, mul_one]
  ring

theorem weighted_monomial_eq_pow_mul_div (m a i j e : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ e) :
    k * x ^ j * y ^ i * w ^ (m * (e - a * i - j)) = w ^ (m * e) * (k * (x / w ^ m) ^ j * (y / w ^ (m * a)) ^ i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j + a * i + r - a * i - j = r by omega, div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem eval_weightedHomogenize2 {a N : ℕ} {G : K[X][X]} (hG : LaurentPoly a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (weightedHomogenize a N G) =
      ξ 2 ^ (2 * N * (a * N)) * evalBivariate8 G (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [evalBivariate8, Polynomial.eval_eq_sum (p := G), Polynomial.sum_def G, Polynomial.eval_finset_sum, weightedHomogenize,
    Polynomial.sum_def G, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [weighted_monomial_eq_pow_mul_div (2 * N) a i j (a * N) hw (weighted_exponent_le_of_mem_coeff_support hG hj)]

theorem pderiv_one_weighted_monomial (k : K) (i j E : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ E : MvPolynomial (Fin 3) K) =
      MvPolynomial.C k * MvPolynomial.X 0 ^ j * ((i : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 ^ (i - 1)) *
        MvPolynomial.X 2 ^ E := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply]
  ring

theorem factor_derivative_monomial (m a N i j : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ a * N) :
    k * x ^ j * ((i : K) * y ^ (i - 1)) * w ^ (m * (a * N - a * i - j)) =
      w ^ (m * (a * (N - 1))) * (k * (x / w ^ m) ^ j * (i : K) * (y / w ^ (m * a)) ^ (i - 1)) := by
  rcases i with _ | i
  · simp
  have hle : j + a * i ≤ a * (N - 1) := by
    rw [Nat.mul_sub_one]
    rw [Nat.mul_succ] at h
    omega
  have hx : a * N - a * (i + 1) - j = a * (N - 1) - a * i - j := by
    rw [Nat.mul_sub_one, Nat.mul_succ]
    rw [Nat.mul_succ] at h
    omega
  rw [hx, Nat.add_sub_cancel]
  have := weighted_monomial_eq_pow_mul_div m a i j (a * (N - 1)) (k := k * (i + 1 : ℕ)) (x := x) (y := y) hw hle
  push_cast at this ⊢
  linear_combination this

theorem eval_pderiv_weightedHomogenize {a N : ℕ} {G : K[X][X]} (hG : LaurentPoly a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (MvPolynomial.pderiv 1 (weightedHomogenize a N G)) =
      ξ 2 ^ (2 * N * (a * (N - 1))) * evalBivariate8 (derivative G) (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [evalBivariate8, Polynomial.derivative_apply, Polynomial.sum_def G, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum,
    weightedHomogenize, Polynomial.sum_def G, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, map_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pderiv_one_weighted_monomial]
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact factor_derivative_monomial (2 * N) a N i j hw (weighted_exponent_le_of_mem_coeff_support hG hj)

theorem eval_renameToZerothCoordinates (ξ : Fin 3 × Fin 2 → K) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval ξ (renameToZerothCoordinates K f) = MvPolynomial.eval (fun j => ξ (j, 0)) f := by
  rw [D.renameToZerothCoordinates, MvPolynomial.eval_rename]
  rfl

end PolynomialIdentities

open PolynomialIdentities in
theorem witt_derivative_and_evaluation_bounds : PolynomialIdentities := by
  intro p _ K _ _ a N G b Δ C0 hA hC
  have hN : 1 ≤ N := by have := hA.N2; omega
  have hf := (D.weighted_homogeneous_intCast_iff _ _ _).2 (weightedHomogenize_isWeightedHomogeneous2 hA.ternaryWittCoeff)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wittFirstCoordinatePolynomial]
    exact D.wittDeriv_first_witt_coord p _ C0 hC.hPderivC
  · rw [D.wittDeriv_embedZero, ← D.weighted_homogeneous_intCast_iff]
    have h := isWeightedHomogeneous_embedZero (p := p) (D.pderiv_is_weighted_homogeneous hf 1)
    convert h using 1
    simp only [homogenizationWeights, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [← D.weighted_homogeneous_intCast_iff]
    exact isWeightedHomogeneous_embedZero hf
  · rw [wittFirstCoordinatePolynomial, ← D.weighted_homogeneous_intCast_iff]
    refine MvPolynomial.IsWeightedHomogeneous.add (D.weighted_homogeneous_sum _ _ fun j _ => ?_) ?_
    · have h := (isWeightedHomogeneous_embedZero (p := p) ((D.pderiv_is_weighted_homogeneous hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (level2 (homogenizationWeights a N) p v : ℤ)) (j, 1))
      convert h using 1
      simp [level2, smul_eq_mul]
      ring
    · exact isWeightedHomogeneous_embedZero ((D.weighted_homogeneous_intCast_iff _ _ _).2 hC.hom)
  · intro ξ h0 hw hΔ
    have hw' : (fun j => ξ (j, 0)) 2 ≠ 0 := hw
    rw [eval_renameToZerothCoordinates, eval_weightedHomogenize2 hA.ternaryWittCoeff _ hw'] at h0
    have hat : evalBivariate8 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hw)
    refine ⟨hat, ?_⟩
    rw [D.wittDeriv_embedZero, eval_renameToZerothCoordinates, eval_pderiv_weightedHomogenize hA.ternaryWittCoeff _ hw']
    refine mul_ne_zero (pow_ne_zero _ hw) ?_
    obtain ⟨q, hq⟩ := hA.hb
    have hE := congrArg (fun u : K[X][X] => evalBivariate8 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N))
      (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a))) hq
    simp only [evalBivariate8, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hΔ hE

end ArithmeticCore.EffectiveDiophantineBounds
