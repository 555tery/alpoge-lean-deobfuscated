/- Reading edition
Proves the bounded graph approximation statement, placing a suitable auxiliary polynomial
difference into the relation ideal times weight-bounded polynomials under the stated
parameter hypotheses.
-/

module
public import P.Roth.H.HomogeneousWittDifferenceLifts
public import P.Roth.G.GraphRelationCoordinateReindexing
public import P.Roth.G.GraphSubstitutionWeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem bounded_graph_approximation : boundedGraphApproximation := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA hExpPow2 hApprox hLamBound _ _ hMAux4 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, hQLeAux⟩ := exists_homogeneous_witt_lift p n d t R F A E hF hA hApprox
  obtain ⟨hQEstimate2, hQLe2⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ indexWeight p auxOnlyWeight a), monomial a (Q.coeff a) with hHerm
  set QuadraticGroupFunctions := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ indexWeight p auxOnlyWeight a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + QuadraticGroupFunctions := by
    rw [hHerm, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hMon : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : WittMultiIndex (fun _ : Option (Fin 3) => n))
      (c : PrimeCoordinates.PrimeFieldClosure p), P (indexWeight p ω a) →
      ∀ b ∈ (monomial a c : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Option (Fin 3) =>
          n)).support, P (indexWeight p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have hHomog7 : Qh ∈ exactWeight p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E := by
    rw [hHerm]
    exact Submodule.sum_mem _ fun a ha =>
      mem_exactWeight_iff.2 (hMon _ (· = E) a _ (mem_exactWeight_iff.1 hQEstimate2 a (Finset.mem_filter.1 ha).1))
  have hIdentity3 : Qh ∈ weightAtLeast p (fun _ : Option (Fin 3) => n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 := by
    rw [hHerm]
    exact Submodule.sum_mem _ fun a ha => mem_weightedDegGeOne.2 (hMon _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have hlAux2 : QuadraticGroupFunctions ∈ exactWeight p (fun _ : Option (Fin 3) =>
      n) (PrimeCoordinates.PrimeFieldClosure p) (degreeWeights d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_exactWeight_iff.2 (hMon _ (· = E) a _ (mem_exactWeight_iff.1 hQEstimate2 a (Finset.mem_filter.1 ha).1))
  have hlt : QuadraticGroupFunctions ∈ weightAtLeast p (fun _ : Option (Fin 3) =>
      n) (PrimeCoordinates.PrimeFieldClosure p) fiberWeights t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weightedDegGeOne.2 (hMon _ ((t : ℝ) ≤ ·) a _ (mem_weightedDegGeOne.1 hQLe2 a (Finset.mem_filter.1 ha).1))
  have hlg : QuadraticGroupFunctions ∈ weightBelow p (fun _ : Option (Fin 3) =>
      n) (PrimeCoordinates.PrimeFieldClosure p) auxOnlyWeight 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      mem_weight_lt_iff.2 (hMon _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have hLow4 := graph_substitution_weight_bounds p n d t R F QuadraticGroupFunctions E lam s M τ hd hF hLamBound hMAux4 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hlAux2, hlt⟩, hlg⟩)
  have hHigh := graph_substitution_mem_relation_mul p n d k R F Qh E hd hF hExpPow2 (Submodule.mem_inf.2 ⟨hHomog7, hIdentity3⟩)
  obtain ⟨hLt12, hLogBound9⟩ := Submodule.mem_inf.1 hLow4
  obtain ⟨hLamBound2, hLogTwo3⟩ := Submodule.mem_inf.1 hLt12
  refine ⟨substitutionHom p n R F QuadraticGroupFunctions, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hLamBound2 a ha).trans hExpPow2, hLogTwo3⟩, hLogBound9⟩, ?_⟩
  have e : renameBinaryToFactorSystem p n R A - substitutionHom p n R F QuadraticGroupFunctions = substitutionHom p n R F Qh := by
    rw [← hQLeAux, hsplit, map_add]
    ring
  rw [e]
  exact hHigh

end ArithmeticCore.Roth2
