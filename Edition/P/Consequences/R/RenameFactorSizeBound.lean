/- Reading edition
Shows that injectively renaming variables preserves degree and size bounds of integer
multivariate polynomials. It then proves a factor size bound by extracting the content and
a primitive part.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements
public import P.Consequences.S.SquarefreePolynomialContentSplitting

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open MvPolynomial

private theorem totalDegree_le_rename {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem sizeBound_of_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : DegreeHeightBound e H (rename f p)) : DegreeHeightBound e H p := by
  refine ⟨(totalDegree_le_rename hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem factor_size_bound_via_content : ContentSplitFromFactorBound := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, hDecomp, hc, hF₁, hcop, hprim⟩ := squarefree_content_decomposition n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, hDecomp, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact sizeBound_of_rename (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H hDecomp hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (hDecomp.trans (mul_comm _ _)) hF0 hsize

end ArithmeticResults.PolynomialSieveBounds
