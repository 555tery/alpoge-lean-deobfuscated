/- Reading edition
Combines weight preservation under coordinate renaming with degree estimates for Frobenius
lifts and substituted Witt monomials to bound the copied polynomials.
-/

import P.Arithmetic.S.StageProductMembershipCriteria
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Weighted2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem copyIndex_eq_rename :
    copyIndex (κ := κ) (φ := φ) (s := s) p n =
      rename (SevenSlotEmbedding.mapCoordIndex (depPrime := fun _ : ι => n) (dep := coordinateDepth ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

theorem copy_index_mem_weight_le {γ : ℝ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)} (hQ : Q ∈ weightAtMost p _ _ 1 γ) :
    copyIndex (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
  rw [copyIndex_eq_rename]
  exact SevenSlotEmbedding.rename_mem_weightedSubmodule _ hQ

theorem frobeniusLift_mem_weightAtMost3 (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) (hP : P.totalDegree ≤ k) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) P ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := homogeneous_lift_exactWeight (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_exactWeight_iff.1 h a ha]
  have hDeltaLeK : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hDeltaLeK

theorem eval_monomial_mem_weightAtMost (ρ : κ → MvPolynomial ι ℤ) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n)
    (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))
      (monomial B 1) ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l) := fun l => by
    have h := genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := PrimeCoordinates.PrimeFieldClosure p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (aeval (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) := fun c => by
    have h := FiltrationTransfer.hasWittDegreeBound_aeval (SevenSlotEmbedding.filtration_mono (p := p)) zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : κ => m + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (indexWeight p 1 B) := by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hz hA

end Weighted2

theorem copied_substitution_weight_bounds : RenamedWittWeightBounds := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  constructor
  · intro j hj f
    have h0 : (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) (u j f)).support ⊆ (u j f).support :=
      support_map_subset _ _
    have h1 : (MvPolynomial.map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) (u j f)).totalDegree ≤ k := by
      refine le_trans ?_ (hu j hj f)
      unfold totalDegree
      exact Finset.sup_mono h0
    exact copy_index_mem_weight_le (frobeniusLift_mem_weightAtMost3 hn _ h1)
  · intro B
    exact copy_index_mem_weight_le (eval_monomial_mem_weightAtMost ρ hρ hn B)

end ArithmeticCore.ConstantTuple2
