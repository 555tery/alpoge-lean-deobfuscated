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
  {dep : ι → ℕ} {K : Type} [CommRing K] {G : Type} [DecidableEq G]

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
    f (incrementEval (p := p) v x t s Q) =
      incrementEval (p := p) v (mapFamily (f : B →+* B') x) (fun j => f (t j)) s Q := by
  unfold incrementEval
  rw [map_evalWitt, mapFamily_add, mapFamily_sum_increment]
  simp only [mapFamily_single_increment]
  rfl

theorem incrementEval_insert {B : Type} [CommRing B] [Algebra K B]
    (v : WittCoordIdx dep) (x : WittFamily p ι B) (t : G → B)
    (s : Finset G) (j : G) (hj : j ∉ s) (Q : WittCoordinatePolynomial K dep) :
    incrementEval (p := p) v x t (insert j s) Q =
      ∑ I ∈ (expandAtSum p dep K Q).support,
        incrementEval (p := p) v x t s (wittDerivative p K I Q) *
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
    incrementEval (p := p) v x (t ∘ e) Finset.univ Q = incrementEval (p := p) v x t Finset.univ Q := by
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
    by_cases huv : u = v
    · rw [if_pos (h.mpr huv), if_pos huv]
    · rw [if_neg (fun he => huv (h.mp he)), if_neg huv]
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
  incrementEval (p := p) v
    (mapFamily (C : WittCoordinatePolynomial K dep →+* MvPolynomial G (WittCoordinatePolynomial K dep))
      (wittVariables p dep K))
    X s Q

theorem mixedIncrementPolynomial_insert (v : WittCoordIdx dep) (s : Finset G)
    (j : G) (hj : j ∉ s) (Q : WittCoordinatePolynomial K dep) :
    mixedIncrementPolynomial (p := p) v (insert j s) Q =
      ∑ I ∈ (expandAtSum p dep K Q).support,
        mixedIncrementPolynomial (p := p) v s (wittDerivative p K I Q) *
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
    change rename (R := A) (e : G → G) (C a) = C a
    exact rename_C (R := A) (e : G → G) a
  unfold mixedIncrementPolynomial
  change (f.restrictScalars K) (incrementEval (p := p) v _ X _ Q) = _
  rw [map_incrementEval, mapFamily_comp]
  change incrementEval (p := p) v (mapFamily ((f : MvPolynomial G A →+* MvPolynomial G A).comp C)
    (wittVariables p dep K)) (fun j => f (X j)) Finset.univ Q = _
  rw [hC]
  simp only [f, rename_X]
  exact incrementEval_reindex e _ _ X _

/-- The universal polynomial with no increments is a constant in the
increment variables. -/
theorem mixedIncrementPolynomial_empty (v : WittCoordIdx dep)
    (Q : WittCoordinatePolynomial K dep) :
    mixedIncrementPolynomial (p := p) (G := G) v ∅ Q = C Q := by
  unfold mixedIncrementPolynomial incrementEval
  simp only [Finset.sum_empty, add_zero]
  let f : WittCoordinatePolynomial K dep →ₐ[K]
      MvPolynomial G (WittCoordinatePolynomial K dep) :=
    (IsScalarTower.toAlgHom K (WittCoordinatePolynomial K dep) _)
  have h := map_evalWitt (p := p) f (wittVariables p dep K) Q
  rw [evalWitt_variables] at h
  exact h.symm

/-- Every increment variable in the polynomial belongs to the increment set.
This proof uses the Taylor insertion formula and does not assume a bound on
the original Witt polynomial's degree. -/
theorem mixedIncrementPolynomial_supported (v : WittCoordIdx dep) (s : Finset G)
    (Q : WittCoordinatePolynomial K dep) :
    mixedIncrementPolynomial (p := p) v s Q ∈
      MvPolynomial.supported (WittCoordinatePolynomial K dep) (↑s : Set G) := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    rw [mixedIncrementPolynomial_empty]
    exact Subalgebra.algebraMap_mem _ _
  | insert j s hj ih =>
    rw [mixedIncrementPolynomial_insert v s j hj]
    refine Subalgebra.sum_mem _ fun I _ => Subalgebra.mul_mem _ ?_ ?_
    · exact supported_mono (by intro u hu; exact Finset.mem_insert_of_mem hu) (ih _)
    · rw [eval_increment_monomial]
      split_ifs
      · exact Subalgebra.pow_mem _
          (Algebra.subset_adjoin ⟨j, Finset.mem_insert_self j s, rfl⟩) _
      · exact Subalgebra.zero_mem _

private theorem coeff_zero_outside {A : Type} [CommRing A] {s : Finset G}
    {P : MvPolynomial G A} (hP : P ∈ MvPolynomial.supported A (↑s : Set G))
    {a : G →₀ ℕ} {j : G} (hj : j ∉ s) (ha : a j ≠ 0) :
    P.coeff a = 0 := by
  classical
  by_contra h
  exact hj (MvPolynomial.mem_supported.1 hP
    (Finset.mem_coe.2 ((mem_vars_iff_mem_support j).2
      ⟨a, MvPolynomial.mem_support_iff.2 h, Finsupp.mem_support_iff.2 ha⟩)))

/-- Exponent one on S and zero off S. -/
def squarefreeExponent (s : Finset G) : G →₀ ℕ :=
  ∑ j ∈ s, Finsupp.single j 1

theorem squarefreeExponent_apply (s : Finset G) (j : G) :
    squarefreeExponent s j = if j ∈ s then 1 else 0 := by
  classical
  unfold squarefreeExponent
  rw [Finsupp.finsetSum_apply]
  by_cases hj : j ∈ s
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Finsupp.single_eq_of_ne hb.symm]
    · exact fun h => (h hj).elim
  · rw [if_neg hj]
    exact Finset.sum_eq_zero fun b hb => by
      have hne : j ≠ b := fun e => hj (e ▸ hb)
      simp [Finsupp.single_eq_of_ne hne]

/-- Isolate the first power of the newly inserted variable. This is an
ordinary polynomial coefficient lemma independent of Witt operations. -/
theorem coeff_squarefree_mul_X_pow {A : Type} [CommRing A]
    (s : Finset G) (j : G) (hj : j ∉ s) (P : MvPolynomial G A)
    (hP : P ∈ MvPolynomial.supported A (↑s : Set G)) (k : ℕ) :
    (P * X j ^ k).coeff (squarefreeExponent (insert j s)) =
      if k = 1 then P.coeff (squarefreeExponent s) else 0 := by
  classical
  have hs : squarefreeExponent (insert j s) = Finsupp.single j 1 + squarefreeExponent s := by
    unfold squarefreeExponent
    rw [Finset.sum_insert hj]
  rw [hs, X_pow_eq_monomial, coeff_mul_monomial', Finsupp.single_le_iff]
  have hval : (Finsupp.single j 1 + squarefreeExponent s) j = 1 := by
    simp [Finsupp.add_apply, squarefreeExponent_apply, hj]
  rw [hval]
  by_cases hk : k = 1
  · subst k
    simp [add_tsub_cancel_left]
  · rw [if_neg hk]
    split_ifs with hle
    · have hk0 : k = 0 := by omega
      subst k
      simp only [Finsupp.single_zero, tsub_zero, mul_one]
      exact coeff_zero_outside hP hj (by rw [hval]; decide)
    · rfl

/-- The squarefree mixed coefficient of independent increments equals
the corresponding power of the single Witt derivative. -/
theorem mixedIncrementPolynomial_squarefree (v : WittCoordIdx dep)
    (s : Finset G) (Q : WittCoordinatePolynomial K dep) :
    (mixedIncrementPolynomial (p := p) v s Q).coeff (squarefreeExponent s) =
      (wittDerivative p K (Finsupp.single v 1) ^ s.card) Q := by
  classical
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    rw [mixedIncrementPolynomial_empty]
    simp [squarefreeExponent]
  | insert j s hj ih =>
    rw [mixedIncrementPolynomial_insert v s j hj, MvPolynomial.coeff_sum,
      Finset.card_insert_of_notMem hj, pow_succ, Module.End.mul_apply]
    let I₀ : WittMultiIndex dep := Finsupp.single v 1
    have term (I : WittMultiIndex dep) :
        (mixedIncrementPolynomial (p := p) v s (wittDerivative p K I Q) *
          evalWitt K dep (singleCoordinateFamily p v.1.1 v.1.2
            (X j : MvPolynomial G (WittCoordinatePolynomial K dep))) (monomial I 1)).coeff
              (squarefreeExponent (insert j s)) =
          if I = I₀ then
            (mixedIncrementPolynomial (p := p) v s (wittDerivative p K I₀ Q)).coeff
              (squarefreeExponent s) else 0 := by
      rw [eval_increment_monomial]
      by_cases hI : I = Finsupp.single v (I v)
      · rw [if_pos hI, coeff_squarefree_mul_X_pow s j hj _
          (mixedIncrementPolynomial_supported v s _) (I v)]
        by_cases hk : I v = 1
        · have h : I = I₀ := hI.trans (by rw [hk]; rfl)
          simp [hk, h]
        · have h : I ≠ I₀ := fun he => hk (by rw [he]; simp [I₀])
          simp [hk, h]
      · have h : I ≠ I₀ := fun he => hI (by rw [he]; simp [I₀])
        simp [hI, h]
    simp_rw [term]
    rw [Finset.sum_ite_eq']
    by_cases hmem : I₀ ∈ (expandAtSum p dep K Q).support
    · rw [if_pos hmem, ih]
    · rw [if_neg hmem]
      have hz : wittDerivative p K I₀ Q = 0 := by
        rw [wittDerivative_eq_coeff]
        exact MvPolynomial.notMem_support_iff.1 hmem
      rw [hz, map_zero]

end Increments

end RationalAbcReading.Elimination
