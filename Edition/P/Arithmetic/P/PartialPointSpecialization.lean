/- Reading edition
Defines specialization of chosen polynomial variables to point coordinates, proves
composition and kernel monotonicity facts, and bounds the height of a point evaluation
kernel below by the number of variables.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.PointSpecialization

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def specializeOn (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem specializeOn_comp_of_subset (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (specializeOn p T).comp (specializeOn p S) = specializeOn p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [specializeOn, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [specializeOn, hi]

theorem ker_specializeOn_mono (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (specializeOn p S) ≤ RingHom.ker (specializeOn p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← specializeOn_comp_of_subset p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem specializeOn_sub_C (p : ι → k) (S : Set ι) (i : ι) :
    specializeOn p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [specializeOn, hi, MvPolynomial.algebraMap_eq]

theorem X_sub_C_ne_zero3 (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem specializeOn_univ (p : ι → k) (f : MvPolynomial ι k) :
    specializeOn p Set.univ f = C (MvPolynomial.eval p f) := by
  have : specializeOn p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [specializeOn, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem card_le_height_eval_kernel [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (specializeOn p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have hStep17 : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (ker_specializeOn_mono p (hS j)) fun heq => ?_
    have hBounds2 : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (specializeOn p (S (j + 1))) := by
      rw [RingHom.mem_ker, specializeOn_sub_C]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (specializeOn p (S j)) := by
      rw [RingHom.mem_ker, specializeOn_sub_C]
      simpa [S] using X_sub_C_ne_zero3 (p (e.symm j)) (e.symm j)
    exact hout (heq.ge hBounds2)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using hStep17 j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have hSumNondeg : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : specializeOn p (S (Fintype.card ι)) f = 0 := hf
    rw [hSumNondeg, specializeOn_univ] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end ArithmeticCore.ValuedFunctionFields.curve2.PointSpecialization
