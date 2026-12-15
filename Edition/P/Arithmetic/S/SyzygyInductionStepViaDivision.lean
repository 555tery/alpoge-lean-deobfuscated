/- Reading edition
Conjugates matrix–vector products by an automorphism and uses bounded division and
diagonalization inputs to prove the inductive step for syzygy degree bounds.
-/

module
public import P.Arithmetic.S.SyzygyBoundsUnderDegreePreservingAutomorphisms
public import P.Arithmetic.S.SyzygyBoundInductionByVariableLift

@[expose] public section

noncomputable section

namespace ArithmeticCore.Specialization12

open MvPolynomial Matrix Fintype

theorem map_mulVec_eq_conj {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem syzygy_step_of_division : SyzygyStepAssembly := by
  intro hRefl2 hDivEq2 hCramer2 n β hβ g k μ ι _ _ _ _ A hsize hdeg
  classical
  show SyzygyDegreeBound2 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, hDiscNeZero, hTotalDeg, ha, hc, hdiag, hKer⟩ :=
    hCramer2 k (Fin (n + 1)) μ ι g A (by omega) hdeg
  obtain ⟨ψ, hψ, hPsiDisc⟩ := hRefl2 k n Δ hDiscNeZero
  refine SyzygyDegreeBound2.of_degree_preserving_equiv ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine syzygy_bound_of_diagonal hDivEq2 hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact hTotalDeg
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, map_mulVec_eq_conj] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [map_mulVec_eq_conj, hKer _ h1]
    funext m
    simp

end ArithmeticCore.Specialization12
