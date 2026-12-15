import RationalAbc.Elimination.PrimeOrbitCancellation
import Mathlib.GroupTheory.GroupAction.DomAct.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Diagonal coefficient cancellation

Alternative proof ingredient for P.M62172:w482457, s = 1.
The regular action on bounded exponent vectors avoids enumerating
unbounded Finsupp types. In total degree p, only the constant-one
exponent vector can be fixed by a group of order p. The diagonal
substitution formula is separated from the Witt-specific application.
-/

open Fintype MulAction MvPolynomial Finsupp
open scoped BigOperators

noncomputable section
namespace RationalAbcReading.Elimination

def unitExponent (p : ℕ) [Fact p.Prime] {G : Type} : G → Fin (p + 1) :=
  fun _ => ⟨1, Nat.lt_succ_of_le (Fact.out : p.Prime).one_lt.le⟩

def exponentDegree {p : ℕ} {G : Type} [Fintype G] (a : G → Fin (p + 1)) : ℕ :=
  ∑ g, (a g : ℕ)

theorem sum_degree_prime_eq_constant_one {p : ℕ} [Fact p.Prime]
    {G R : Type} [Group G] [Fintype G] [DecidableEq G] [CommRing R] [CharP R p]
    (hcard : Fintype.card G = p) (f : (G → Fin (p + 1)) → R)
    (hf : ∀ g : DomMulAct G, ∀ a, f (g • a) = f a)
    (hz : ∀ a, exponentDegree a ≠ p → f a = 0) :
    ∑ a : G → Fin (p + 1), f a = f (unitExponent p) := by
  classical
  letI : Fintype (DomMulAct G) := Fintype.ofEquiv G DomMulAct.mk
  have hcard' : Nat.card (DomMulAct G) = p := by
    rw [← Nat.card_congr (DomMulAct.mk : G ≃ DomMulAct G), Nat.card_eq_fintype_card, hcard]
  have hPG : IsPGroup p (DomMulAct G) := by
    apply IsPGroup.of_card_dvd_pow (n := 1)
    rw [hcard', pow_one]
    all_goals exact dvd_refl p
  letI : Fintype (fixedPoints (DomMulAct G) (G → Fin (p + 1))) := Fintype.ofFinite _
  rw [sum_invariant_eq_sum_fixedPoints hPG f hf]
  let a₀ : fixedPoints (DomMulAct G) (G → Fin (p + 1)) :=
    ⟨unitExponent p, fun _ => rfl⟩
  have heq (a : fixedPoints (DomMulAct G) (G → Fin (p + 1)))
      (ha : exponentDegree a.1 = p) : a = a₀ := by
    have hc (g : G) : a.1 g = a.1 1 := by
      have e := congrFun (mem_fixedPoints.mp a.2 (DomMulAct.mk g)) (1 : G)
      simpa only [DomMulAct.smul_apply, Equiv.symm_apply_apply, smul_eq_mul, mul_one] using e
    have hsum : exponentDegree a.1 = p * (a.1 1 : ℕ) := by
      unfold exponentDegree
      simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hmul : p * (a.1 1 : ℕ) = p * 1 := by rw [← hsum, ha, mul_one]
    have hval : (a.1 1 : ℕ) = 1 :=
      mul_left_cancel₀ (Fact.out : p.Prime).ne_zero hmul
    apply Subtype.ext
    funext g
    apply Fin.ext
    exact (congrArg Fin.val (hc g)).trans hval
  rw [Finset.sum_eq_single a₀]
  · rfl
  · intro a _ hne
    exact hz a.1 (fun h => hne (heq a h))
  · simp

def boundedExponent {p : ℕ} {G : Type} [Fintype G] (a : G → Fin (p + 1)) : G →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun g => (a g : ℕ))

private def capExponent (p : ℕ) {G : Type} (a : G →₀ ℕ) : G → Fin (p + 1) :=
  fun g => ⟨min (a g) p, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem bounded_cap {p : ℕ} {G : Type} [Fintype G] {a : G →₀ ℕ}
    (ha : (∑ g, a g) = p) : boundedExponent (capExponent p a) = a := by
  ext g
  change min (a g) p = a g
  apply min_eq_left
  rw [← ha]
  exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)

def diagonal {G R : Type} [CommRing R] : MvPolynomial G R →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

theorem diagonal_coeff_as_bounded_sum {G R : Type} [Fintype G] [DecidableEq G] [CommRing R]
    (p : ℕ) (H : MvPolynomial G R) :
    (diagonal H).coeff p =
      ∑ a : G → Fin (p + 1), if exponentDegree a = p then H.coeff (boundedExponent a) else 0 := by
  classical
  calc
    (diagonal H).coeff p =
      ∑ b ∈ H.support, if (∑ g, b g) = p then H.coeff b else 0 := by
        conv_lhs => rw [H.as_sum]
        rw [map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [diagonal, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow]
        simp only [eq_comm]
    _ = _ := by
      refine Finset.sum_bij_ne_zero (fun b _ _ => capExponent p b)
        (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro b₁ _ h₁ b₂ _ h₂ e
        have hd₁ : (∑ g, b₁ g) = p := by by_contra hn; exact h₁ (if_neg hn)
        have hd₂ : (∑ g, b₂ g) = p := by by_contra hn; exact h₂ (if_neg hn)
        exact (bounded_cap hd₁).symm.trans ((congrArg boundedExponent e).trans (bounded_cap hd₂))
      · intro a _ hne
        have hd : exponentDegree a = p := by by_contra hn; exact hne (if_neg hn)
        have hc : H.coeff (boundedExponent a) ≠ 0 := by simpa only [if_pos hd] using hne
        have hb : (∑ g, boundedExponent a g) = p := hd
        refine ⟨boundedExponent a, MvPolynomial.mem_support_iff.2 hc, ?_, ?_⟩
        · simpa only [if_pos hb] using hc
        · funext g
          apply Fin.ext
          exact min_eq_left (Nat.le_of_lt_succ (a g).isLt)
      · intro b _ hb
        have hd : (∑ g, b g) = p := by by_contra hn; exact hb (if_neg hn)
        have hcap := bounded_cap hd
        have he : exponentDegree (capExponent p b) = p := by
          change (∑ g, boundedExponent (capExponent p b) g) = p
          rw [hcap, hd]
        rw [if_pos hd, if_pos he, hcap]

/-- A coefficientwise invariant polynomial has its degree-p diagonal
coefficient equal to the coefficient of the squarefree product of all
variables. Only the invariance, not any Witt-specific identity, is assumed. -/
theorem diagonal_coeff_prime {p : ℕ} [Fact p.Prime]
    {G R : Type} [Group G] [Fintype G] [DecidableEq G] [CommRing R] [CharP R p]
    (hcard : Fintype.card G = p) (H : MvPolynomial G R)
    (hsym : ∀ g : DomMulAct G, ∀ a : G → Fin (p + 1),
      H.coeff (boundedExponent (g • a)) = H.coeff (boundedExponent a)) :
    (diagonal H).coeff p = H.coeff (boundedExponent (unitExponent p)) := by
  classical
  rw [diagonal_coeff_as_bounded_sum]
  have hd (g : DomMulAct G) (a : G → Fin (p + 1)) :
      exponentDegree (g • a) = exponentDegree a := by
    unfold exponentDegree
    let e : G ≃ G :=
      { toFun := fun j => DomMulAct.mk.symm g * j
        invFun := fun j => (DomMulAct.mk.symm g)⁻¹ * j
        left_inv := fun j => by simp [← mul_assoc]
        right_inv := fun j => by simp [← mul_assoc] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have h := sum_degree_prime_eq_constant_one hcard
    (fun a => if exponentDegree a = p then H.coeff (boundedExponent a) else 0)
    (fun g a => by rw [hd, hsym]) (fun a ha => if_neg ha)
  rw [h]
  have hunit : exponentDegree (unitExponent p : G → Fin (p + 1)) = p := by
    simp [exponentDegree, unitExponent, hcard]
  rw [if_pos hunit]

end RationalAbcReading.Elimination
