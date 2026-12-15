import RationalAbc.Auxiliary.Calculus
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.WittVector.Identities

/-!
# Single-coordinate Witt families and prime shifts

Project 11, P.M42112. Original mathematics: Alpöge–Anonymous–Claude.
Restrict a Witt-coordinate polynomial to one coordinate, compute
the effect of multiplication of a Witt family by p, and compare
coefficients of a polynomial whose evaluations are multiplicative
under Witt addition. These statements are prerequisites of P.M62172;
they do not yet identify powers of derivative operators.

The proof is adapted to the shared evalWitt and WittCoordinatePolynomial
definitions. The single-coordinate family is written directly using
WittVector.mk.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

-- Project 11 · P.M42112 · lines 12–12
def restrictToCoordinate (v : WittCoordIdx dep) : WittCoordinatePolynomial A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

-- Project 11 · P.M42112 · lines 14–27
theorem coeff_restrictToCoordinate (v : WittCoordIdx dep) (T : WittCoordinatePolynomial A dep) (s : ℕ) : (restrictToCoordinate v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [restrictToCoordinate, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', restrictToCoordinate, aeval_X, ← restrictToCoordinate]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

-- Project 11 · P.M42112 · lines 29–29
def singleCoordinateFamily (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : WittFamily p ι S := Pi.single l (WittVector.mk p fun j => if j = i then τ else 0)

-- Project 11 · P.M42112 · lines 31–37
theorem coeff_singleCoordinateFamily {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleCoordinateFamily p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold singleCoordinateFamily
  by_cases h : l' = l
  · subst h
    simp [WittVector.coeff_mk]
  · simp [h]

-- Project 11 · P.M42112 · lines 39–48
theorem prime_nsmul_singleCoordinateFamily {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleCoordinateFamily p l i τ = singleCoordinateFamily p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff_singleCoordinateFamily]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff_singleCoordinateFamily, coeff_singleCoordinateFamily]
    simp [(Fact.out : p.Prime).ne_zero]

-- Project 11 · P.M42112 · lines 50–61
theorem eval_singleCoordinate_expand (v : WittCoordIdx dep) (m : ℕ) (T : WittCoordinatePolynomial A dep) :
    evalWitt A dep (singleCoordinateFamily p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (restrictToCoordinate v T) := by
  have : evalWitt A dep (singleCoordinateFamily p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (restrictToCoordinate v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [evalWitt_X, coeff_singleCoordinateFamily, AlgHom.comp_apply, restrictToCoordinate, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

-- Evaluation at zero is the constant coefficient; no decidable equality is needed.
omit [DecidableEq ι] in
private theorem eval_zero_family {S : Type} [CommRing S] [Algebra A S]
    (Q : WittCoordinatePolynomial A dep) :
    evalWitt A dep (0 : WittFamily p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have heq : evalWitt A dep (0 : WittFamily p ι S) =
      aeval (0 : WittCoordIdx dep → S) := by
    refine algHom_ext fun u => ?_
    rw [evalWitt_X, aeval_X]
    simp
  rw [heq, MvPolynomial.aeval_zero]

omit [DecidableEq ι] in
-- Project 11 · P.M42112 · lines 64–69
theorem multiplicative_eval_nsmul {S : Type} [CommRing S] [Algebra A S] {T : WittCoordinatePolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittFamily p ι S, evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T) (x : WittFamily p ι S) (k : ℕ) :
    evalWitt A dep (k • x) T = evalWitt A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, eval_zero_family, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

-- Project 11 · P.M42112 · lines 71–78
theorem coeff_prime_shift [CharP A p] {T : WittCoordinatePolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : WittFamily p ι (Polynomial A), evalWitt A dep (x + y) T = evalWitt A dep x T * evalWitt A dep y T) (v : WittCoordIdx dep) (s : ℕ) :
    (evalWitt A dep (singleCoordinateFamily p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := eval_singleCoordinate_expand (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← prime_nsmul_singleCoordinateFamily, multiplicative_eval_nsmul h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeff_restrictToCoordinate, frobenius_def]

-- Project 11 · P.M42112 · lines 80–88
theorem eval_above_depth {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : WittCoordinatePolynomial A dep) :
    evalWitt A dep (singleCoordinateFamily p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : evalWitt A dep (singleCoordinateFamily p l (dep l) τ) = evalWitt A dep (0 : WittFamily p ι S) := by
    refine algHom_ext fun u => ?_
    rw [evalWitt_X, evalWitt_X, coeff_singleCoordinateFamily, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, eval_zero_family]

end RationalAbcReading.Elimination
