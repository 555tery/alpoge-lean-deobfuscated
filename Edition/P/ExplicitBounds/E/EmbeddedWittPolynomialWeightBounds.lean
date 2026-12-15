/- Reading edition
Combines weight preservation under the base embedding with degree estimates for Frobenius
lifts and monomials evaluated on polynomial Witt families.
-/

import P.ExplicitBounds.P.PrimeDefectBoundStatements
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {ι κ φ : Type} {n s : ℕ} {p : ℕ} [Fact p.Prime]

private theorem embedBase_mem_weightAtMost {γ : ℝ} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}
    (hQ : Q ∈ weightAtMost p _ _ 1 γ) :
    embedBase (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (defectDepth ι κ φ n s) _ 1 γ :=
  SevenSlotEmbedding.rename_mem_weightedSubmodule (dep := defectDepth ι κ φ n s) (φ := Sum.inl) (fun _ => rfl) hQ

private theorem frobeniusLift_mem_weightAtMost [Finite ι] (hn : 0 < n) {k : ℕ} {P : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)}
    (hP : P.totalDegree ≤ k) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) P ∈ weightAtMost p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  classical
  cases nonempty_fintype ι
  rw [← sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_exactWeight_iff.1 (homogeneous_lift_exactWeight (fun _ => hn) (homogeneousComponent_isHomogeneous δ P)) a ha]
  exact_mod_cast (Finset.mem_range_succ_iff.1 hδ).trans hP

private theorem eval_relation_monomial_weight_le [Finite ι] [Finite κ] (ρ : κ → MvPolynomial ι ℤ) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (hn : 0 < n) (B : WittMultiIndex fun _ : κ => n) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) (monomial B 1) ∈
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p 1 B) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu (l : ι) : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ)
      1 m (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p) l) := by
    simpa using genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := PrimeCoordinates.PrimeFieldClosure p)
      (n := m + 1) Finset.univ l m
  have hz (c : κ) : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      m + 1) (PrimeCoordinates.PrimeFieldClosure p) (m + 1) Finset.univ)
      (k : ℤ) m (aeval (wittVariables p (fun _ : ι => m + 1) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) := by
    simpa using FiltrationTransfer.hasWittDegreeBound_aeval (SevenSlotEmbedding.filtration_mono (p := p)) zero_le_one hu (hρ c)
  refine SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hz (mem_weightAtMost_iff.2 fun a ha => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

theorem embedded_weight_bounds : EmbeddedWeightBounds := by
  intro ι κ φ _ _ _ n s k ρ u p _ hn hρ hu
  refine ⟨fun j hj f => embedBase_mem_weightAtMost (frobeniusLift_mem_weightAtMost hn ?_),
    fun B => embedBase_mem_weightAtMost (eval_relation_monomial_weight_le ρ hρ hn B)⟩
  exact (Finset.sup_mono (support_map_subset _ _)).trans (hu j hj f)

end ArithBounds.PrimeDefectBounds
