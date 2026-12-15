/- Reading edition
Proves that embedding two Witt variables by coordinate renaming preserves weighted degree
bounds and commutes with the Frobenius lift.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithmeticCore.AbcCriteria
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex ev_genericWitt_eq_rename
    wittMap_rename_genericWitt rename_mem_weightedSubmodule)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem embed_two_variables_eq_rename :
    embedTwoVariables p K r m = rename (mapCoordIndex (Sum.inl : Fin 2 → PointIndex r)
      (depPrime := constantDepth 2 (m + 1)) (dep := fun _ : PointIndex r => m + 1) fun _ => rfl) :=
  ev_genericWitt_eq_rename (p := p) _

private theorem map_embed_two_variables_witt_variables (i : Fin 2) :
    WittVector.map (embedTwoVariables p K r m).toRingHom (wittVariables p (constantDepth 2 (m + 1)) K i) =
      wittVariables p (fun _ : PointIndex r => m + 1) K (.inl i) := by
  rw [embed_two_variables_eq_rename]
  exact wittMap_rename_genericWitt _ i

private theorem embed_two_variables_frobenius_lift (f : MvPolynomial (Fin 2) K) :
    embedTwoVariables p K r m (wittFrobeniusSubstitution p _ K f) = wittFrobeniusSubstitution p _ K (rename Sum.inl f) := by
  have key : (embedTwoVariables p K r m).comp (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K) =
      (wittFrobeniusSubstitution p (fun _ : PointIndex r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow,
      ← map_embed_two_variables_witt_variables p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem embed_two_variables_mem_weight_at_most (τ : PointIndex r → ℝ) (γ : ℝ) (P : CoordPolynomial K (constantDepth 2 (m + 1)))
    (hP : P ∈ weightAtMost p _ K (fun i => τ (.inl i)) γ) : embedTwoVariables p K r m P ∈ weightAtMost p _ K τ γ := by
  rw [embed_two_variables_eq_rename]
  exact rename_mem_weightedSubmodule (ω := τ) _ hP

end

theorem weight_transfer_spec : WeightTransferSpec := fun p _ K _ r m =>
  ⟨embed_two_variables_mem_weight_at_most p K r m, embed_two_variables_frobenius_lift p K r m⟩

end ArithmeticCore.AbcCriteria
