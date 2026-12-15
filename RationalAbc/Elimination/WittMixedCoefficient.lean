import RationalAbc.Elimination.SingleCoordinateWitt
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Iterated single-coordinate Witt increments

Alternative coefficient proof of P.M62172:w482457 (s = 1).
The finite-set translation polynomial is defined over an arbitrary
coefficient algebra. Its naturality, finite Taylor expansion at a new
increment, and regular permutation symmetry are separated from the
mixed-coefficient induction and prime diagonal cancellation.
These are candidate auxiliary lemmas, not a claim of completed shift.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary

noncomputable section
namespace RationalAbcReading.Elimination

section Increments

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [CommRing K] {G : Type}

private theorem mapFamily_zero_increment {B B' : Type} [CommRing B] [CommRing B']
    (f : B →+* B') : mapFamily (p := p) (ι := ι) f 0 = 0 := by
  funext l
  exact map_zero (WittVector.map f)

private theorem mapFamily_sum_increment {B B' : Type} [CommRing B] [CommRing B']
    (f : B →+* B') (s : Finset G) (z : G → WittFamily p ι B) :
    mapFamily f (∑ j ∈ s, z j) = ∑ j ∈ s, mapFamily f (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mapFamily_zero_increment]
  | insert j s hj ih => rw [Finset.sum_insert hj, mapFamily_add, ih, Finset.sum_insert hj]

private theorem mapFamily_single_increment {B B' : Type} [CommRing B] [CommRing B']
    (f : B →+* B') (v : WittCoordIdx dep) (t : B) :
    mapFamily f (singleCoordinateFamily p v.1.1 v.1.2 t) =
      singleCoordinateFamily p v.1.1 v.1.2 (f t) := by
  funext l
  ext j
  rw [mapFamily, WittVector.map_coeff, coeff_singleCoordinateFamily, coeff_singleCoordinateFamily]
  split_ifs <;> simp

/-- Evaluate at a base Witt point plus independent single-coordinate increments. -/
def incrementEval {B : Type} [CommRing B] [Algebra K B]
    (v : WittCoordIdx dep) (x : WittFamily p ι B) (t : G → B)
    (s : Finset G) (Q : WittCoordinatePolynomial K dep) : B :=
  evalWitt K dep (x + ∑ j ∈ s, singleCoordinateFamily p v.1.1 v.1.2 (t j)) Q

theorem map_incrementEval {B B' : Type} [CommRing B] [CommRing B']
    [Algebra K B] [Algebra K B'] (f : B →ₐ[K] B')
    (v : WittCoordIdx dep) (x : WittFamily p ι B) (t : G → B)
    (s : Finset G) (Q : WittCoordinatePolynomial K dep) :
    f (incrementEval v x t s Q) =
      incrementEval v (mapFamily (f : B →+* B') x) (fun j => f (t j)) s Q := by
  unfold incrementEval
  rw [map_evalWitt, mapFamily_add, mapFamily_sum_increment]
  simp only [mapFamily_single_increment]

theorem incrementEval_insert {B : Type} [CommRing B] [Algebra K B]
    (v : WittCoordIdx dep) (x : WittFamily p ι B) (t : G → B)
    (s : Finset G) (j : G) (hj : j ∉ s) (Q : WittCoordinatePolynomial K dep) :
    incrementEval v x t (insert j s) Q =
      ∑ I ∈ (expandAtSum p dep K Q).support,
        incrementEval v x t s (wittDerivative p K I Q) *
          evalWitt K dep (singleCoordinateFamily p v.1.1 v.1.2 (t j)) (monomial I 1) := by
  classical
  unfold incrementEval
  rw [Finset.sum_insert hj]
  have hsum : x + (singleCoordinateFamily p v.1.1 v.1.2 (t j) + ∑ k ∈ s, singleCoordinateFamily p v.1.1 v.1.2 (t k)) =
      (x + ∑ k ∈ s, singleCoordinateFamily p v.1.1 v.1.2 (t k)) + singleCoordinateFamily p v.1.1 v.1.2 (t j) := by
    ac_rfl
  rw [hsum]
  exact evalWitt_add _ _ Q (Finset.Subset.refl _)

theorem incrementEval_reindex {B : Type} [CommRing B] [Algebra K B]
    [Fintype G] (e : G ≃ G) (v : WittCoordIdx dep) (x : WittFamily p ι B)
    (t : G → B) (Q : WittCoordinatePolynomial K dep) :
    incrementEval v x (t ∘ e) Finset.univ Q = incrementEval v x t Finset.univ Q := by
  unfold incrementEval
  have hs : (∑ j : G, singleCoordinateFamily p v.1.1 v.1.2 ((t ∘ e) j)) =
      ∑ j : G, singleCoordinateFamily p v.1.1 v.1.2 (t j) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hs]

/-- Only a pure power of the selected coordinate survives evaluation
at a one-coordinate increment. -/
theorem eval_increment_monomial {B : Type} [CommRing B] [Algebra K B]
    (v : WittCoordIdx dep) (t : B) (I : WittMultiIndex dep) :
    evalWitt K dep (singleCoordinateFamily p v.1.1 v.1.2 t) (monomial I 1) =
      if I = Finsupp.single v (I v) then t ^ (I v) else 0 := by
  classical
  change aeval (fun u : WittCoordIdx dep =>
    (singleCoordinateFamily p v.1.1 v.1.2 t u.1.1).coeff u.1.2) (monomial I (1 : K)) = _
  rw [aeval_monomial, map_one, one_mul]
  have hpoint (u : WittCoordIdx dep) :
      (singleCoordinateFamily p v.1.1 v.1.2 t u.1.1).coeff u.1.2 =
        if u = v then t else 0 := by
    rw [coeff_singleCoordinateFamily]
    have h : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [h]
  simp_rw [hpoint]
  split_ifs with hI
  · conv_lhs => rw [hI]
    simp [Finsupp.prod_single_index]
  · obtain ⟨u, huv, hu⟩ : ∃ u : WittCoordIdx dep, u ≠ v ∧ I u ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      ext u
      by_cases he : u = v
      · subst u
        simp
      · simp [Finsupp.single_eq_of_ne he, h u he]
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hu) ?_
    rw [if_neg huv, zero_pow hu]

/-- The universal polynomial of independent increments, with coefficients in
the original Witt-coordinate polynomial algebra. -/
def mixedIncrementPolynomial (v : WittCoordIdx dep) (s : Finset G)
    (Q : WittCoordinatePolynomial K dep) :
    MvPolynomial G (WittCoordinatePolynomial K dep) :=
  incrementEval v
    (mapFamily (C : WittCoordinatePolynomial K dep →+* MvPolynomial G (WittCoordinatePolynomial K dep))
      (wittVariables p dep K))
    X s Q

theorem mixedIncrementPolynomial_insert (v : WittCoordIdx dep) (s : Finset G)
    (j : G) (hj : j ∉ s) (Q : WittCoordinatePolynomial K dep) :
    mixedIncrementPolynomial (p := p) v (insert j s) Q =
      ∑ I ∈ (expandAtSum p dep K Q).support,
        mixedIncrementPolynomial v s (wittDerivative p K I Q) *
          evalWitt K dep (singleCoordinateFamily p v.1.1 v.1.2
            (X j : MvPolynomial G (WittCoordinatePolynomial K dep))) (monomial I 1) :=
  incrementEval_insert _ _ _ _ _ hj _

theorem mixedIncrementPolynomial_rename [Fintype G] (e : G ≃ G)
    (v : WittCoordIdx dep) (Q : WittCoordinatePolynomial K dep) :
    rename e (mixedIncrementPolynomial (p := p) v (Finset.univ : Finset G) Q) =
      mixedIncrementPolynomial (p := p) v Finset.univ Q := by
  let A := WittCoordinatePolynomial K dep
  let f : MvPolynomial G A →ₐ[A] MvPolynomial G A := rename e
  have hC : (f : MvPolynomial G A →+* MvPolynomial G A).comp
      (C : A →+* MvPolynomial G A) = C := by
    ext a
    exact rename_C _ _
  unfold mixedIncrementPolynomial
  change (f.restrictScalars K) (incrementEval v _ X _ Q) = _
  rw [map_incrementEval, mapFamily_comp]
  change incrementEval v (mapFamily ((f : MvPolynomial G A →+* MvPolynomial G A).comp C)
    (wittVariables p dep K)) (fun j => f (X j)) Finset.univ Q = _
  rw [hC]
  simp only [f, rename_X]
  exact incrementEval_reindex e _ _ X _

end Increments

end RationalAbcReading.Elimination
