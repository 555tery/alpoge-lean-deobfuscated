import RationalAbc.Elimination.PrimeDiagonalCoefficient
import RationalAbc.Elimination.WittMixedCoefficient
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Prime shift of the first Witt derivative by cyclic coefficients

Project 11, P.M62172:w482457 (s = 1), adapted proof.
Original mathematics: Alpöge–Anonymous–Claude.

The mixed coefficient of p independent increments is the p-th power
of the first derivative. Symmetry identifies this with the p-th
coefficient after diagonal substitution. The single-coordinate Witt
p-multiple then identifies it with the first derivative one level up.
This is a candidate replacement for the original operator-algebra
argument; its imported auxiliary lemmas require kernel verification.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary

noncomputable section
namespace RationalAbcReading.Elimination

section Shift

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K] [CharP K p]

local notation "A" => WittCoordinatePolynomial K dep

private theorem baseEval_polynomial (Q : A) :
    evalWitt K dep
      (mapFamily (p := p) (Polynomial.C : A →+* Polynomial A) (wittVariables p dep K)) Q =
    Polynomial.C Q := by
  let f : A →ₐ[K] Polynomial A := IsScalarTower.toAlgHom K A _
  have h := map_evalWitt (p := p) f (wittVariables p dep K) Q
  rw [evalWitt_variables] at h
  exact h.symm

/-- Diagonal specialization evaluates at the sum of p equal increments. -/
theorem diagonal_mixedIncrementPolynomial {G : Type} [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = p) (v : WittCoordIdx dep) (Q : A) :
    diagonal (mixedIncrementPolynomial (p := p) v (Finset.univ : Finset G) Q) =
      evalWitt K dep
        (mapFamily (Polynomial.C : A →+* Polynomial A) (wittVariables p dep K) +
          p • singleCoordinateFamily p v.1.1 v.1.2 (Polynomial.X : Polynomial A)) Q := by
  let f : MvPolynomial G A →ₐ[A] Polynomial A := aeval (fun _ => Polynomial.X)
  have hc : (f : MvPolynomial G A →+* Polynomial A).comp (C : A →+* MvPolynomial G A) =
      (Polynomial.C : A →+* Polynomial A) := by
    ext a
    simp [f, Polynomial.algebraMap_apply]
  change (f.restrictScalars K) (mixedIncrementPolynomial (p := p) v Finset.univ Q) = _
  unfold mixedIncrementPolynomial
  rw [map_incrementEval, mapFamily_comp]
  change incrementEval (p := p) v
    (mapFamily ((f : MvPolynomial G A →+* Polynomial A).comp C) (wittVariables p dep K))
    (fun j : G => f (X j)) Finset.univ Q = _
  rw [hc]
  simp only [f, aeval_X, incrementEval, Finset.sum_const, Finset.card_univ, hcard]

/-- The coefficient at degree p after a shifted increment t^p is the
first derivative in the shifted coordinate. -/
theorem coeff_shifted_increment (w : WittCoordIdx dep) (Q : A) :
    (evalWitt K dep
      (mapFamily (Polynomial.C : A →+* Polynomial A) (wittVariables p dep K) +
        singleCoordinateFamily p w.1.1 w.1.2 (Polynomial.X ^ p : Polynomial A)) Q).coeff p =
      wittDerivative p K (Finsupp.single w 1) Q := by
  classical
  rw [evalWitt_add _ _ Q (Finset.Subset.refl _), Polynomial.finsetSum_coeff]
  let I₀ : WittMultiIndex dep := Finsupp.single w 1
  have term (I : WittMultiIndex dep) :
      (evalWitt K dep
        (mapFamily (Polynomial.C : A →+* Polynomial A) (wittVariables p dep K))
        (wittDerivative p K I Q) *
        evalWitt K dep (singleCoordinateFamily p w.1.1 w.1.2 (Polynomial.X ^ p : Polynomial A))
          (monomial I 1)).coeff p =
      if I = I₀ then wittDerivative p K I₀ Q else 0 := by
    rw [baseEval_polynomial, eval_increment_monomial]
    by_cases hI : I = Finsupp.single w (I w)
    · rw [if_pos hI, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
      have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      have he : p = p * I w ↔ I w = 1 := by
        constructor
        · intro h
          exact mul_left_cancel₀ hp (by simpa using h.symm : p * I w = p * 1)
        · intro h
          simp [h]
      rw [he]
      by_cases hk : I w = 1
      · have h : I = I₀ := hI.trans (by rw [hk]; rfl)
        simp [hk, h]
      · have h : I ≠ I₀ := fun e => hk (by rw [e]; simp [I₀])
        simp [hk, h]
    · have h : I ≠ I₀ := fun e => hI (by rw [e]; simp [I₀])
      simp [hI, h]
  simp_rw [term]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · symm
    rw [wittDerivative_eq_coeff]
    exact MvPolynomial.notMem_support_iff.1 hm

private theorem coefficient_invariant_of_rename {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (v : WittCoordIdx dep) (Q : A)
    (g : DomMulAct G) (a : G → Fin (p + 1)) :
    (mixedIncrementPolynomial (p := p) v (Finset.univ : Finset G) Q).coeff (boundedExponent (g • a)) =
    (mixedIncrementPolynomial (p := p) v Finset.univ Q).coeff (boundedExponent a) := by
  let e : G ≃ G :=
    { toFun := fun j => (DomMulAct.mk.symm g)⁻¹ * j
      invFun := fun j => DomMulAct.mk.symm g * j
      left_inv := fun j => by simp [← mul_assoc]
      right_inv := fun j => by simp [← mul_assoc] }
  have he : (boundedExponent a).mapDomain e = boundedExponent (g • a) := by
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    rfl
  rw [← he, ← mixedIncrementPolynomial_rename e v Q]
  exact MvPolynomial.coeff_rename_mapDomain e e.injective _ _

/-- Adjacent first-derivative shift in characteristic p, s = 1 case
of the original operator identity. -/
theorem first_witt_derivative_prime_shift_cyclic
    (v w : WittCoordIdx dep) (hslot : v.1.1 = w.1.1)
    (hlevel : v.1.2 + 1 = w.1.2) :
    wittDerivative p K (Finsupp.single v 1) ^ p =
      wittDerivative p K (Finsupp.single w 1) := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let G := Multiplicative (ZMod p)
  letI : CharP A p := charP_of_injective_ringHom
    (f := (C : K →+* A)) MvPolynomial.C_injective p
  letI : CharP (Polynomial A) p := charP_of_injective_ringHom
    (f := (Polynomial.C : A →+* Polynomial A)) Polynomial.C_injective p
  have hc : Fintype.card G = p := by
    rw [G, Fintype.card_multiplicative, ZMod.card]
  apply LinearMap.ext
  intro Q
  let H := mixedIncrementPolynomial (p := p) v (Finset.univ : Finset G) Q
  have hunit : boundedExponent (unitExponent p : G → Fin (p + 1)) =
      squarefreeExponent (Finset.univ : Finset G) := by
    ext j
    rw [squarefreeExponent_apply]
    simp [boundedExponent, unitExponent]
  have hd := diagonal_coeff_prime hc H (coefficient_invariant_of_rename v Q)
  rw [hunit] at hd
  calc
    (wittDerivative p K (Finsupp.single v 1) ^ p) Q =
        H.coeff (squarefreeExponent Finset.univ) := by
      dsimp only [H]
      rw [mixedIncrementPolynomial_squarefree, Finset.card_univ, hc]
    _ = (diagonal H).coeff p := hd.symm
    _ = wittDerivative p K (Finsupp.single w 1) Q := by
      dsimp only [H]
      rw [diagonal_mixedIncrementPolynomial hc, prime_nsmul_singleCoordinateFamily, hslot, hlevel]
      exact coeff_shifted_increment w Q

end Shift
end RationalAbcReading.Elimination
