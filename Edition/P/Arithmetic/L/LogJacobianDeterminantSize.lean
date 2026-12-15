/- Reading edition
Bounds the algebraic sizes of a logarithmic Jacobian determinant and its inverse using
entrywise logarithmic derivative estimates and four growth iterations.
-/

module
public import P.Arithmetic.L.LogJacobianRatioReductionStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
open ArithmeticCore.V ArithmeticCore.V.Vojta
open Fintype (card)

namespace LogJacobianSizeBound

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hdeg, hsum⟩, hVal2⟩ := hx
  exact ⟨H, hH, ⟨hdeg.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hVal2⟩

theorem alg_of_size_log_deriv {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (E : IndependentParameterField) (g :
    ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, AlgOfSize2 g E.y (D (E.y i))) (hx : AlgOfSize2 g E.y x) :
    AlgOfSize2 (G (G g)) E.y (D x / x) := by
  obtain ⟨hAlgSizeOf, -, -, -, -, -, -, hSizeG, -⟩ := hL
  have hCoeff2 : AlgOfSize2 (G g) E.y (D x) := hSizeG E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : AlgOfSize2 (G g) E.y x⁻¹ := (hAlgSizeOf E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hAlgSizeOf E (G g) _ _ hCoeff2 hinv).2.1

end LogJacobianSizeBound

theorem log_jacobian_size_of_box_estimates : LogJacobianSizeOfBoxEstimates := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, AlgOfSize2 (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => LogJacobianSizeBound.alg_of_size_log_deriv hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.le_growth_iterate 2 g)
  have hDetAux4 : AlgOfSize2 (G^[3] g) E.y (logJacobianDet D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨LogJacobianSizeBound.alg_of_size_mono2 (hG.lowerTail _).le hDetAux4, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ hDetAux4 hDetAux4).2.2.2.1

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.LogJacobianRatios
