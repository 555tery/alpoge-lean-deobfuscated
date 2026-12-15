/- Reading edition
Stacks truncated inverse symmetric power matrices across several matrices, computing
dimensions of sigma subobjects, comaps and images, and shows the product of linear form
powers is a nonzero exact comap polynomial.
-/

module

public import P.Auxiliary.T.TruncatedFamiliesAndCoordinateChanges
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialTruncation
open SubmoduleModel.Sub FiniteRankModel
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (𝔟 : SaturatedFamily M)
  {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (q : Fin k → ℕ)

def stackedTruncMatrix (e : ℕ) : Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => truncInvSymPow (g i.1) (q i.1) e i.2 j

abbrev sigmaSub (Λ : ∀ v, M.Sub (Fin (q v))) : M.Sub (Σ v, Fin (q v)) := blockProduct (fun v => Sigma.mk v) Λ

theorem dim_sigmaSub (Λ : ∀ v, M.Sub (Fin (q v))) : size2 (sigmaSub q Λ) = ∑ v, size2 (Λ v) :=
  dim_blockProduct_eq_sum Function.bijective_id Λ

theorem comap_sigmaSub_stacked (Λ : ∀ v, M.Sub (Fin (q v))) (e : ℕ) :
    (sigmaSub q Λ).comap2 (stackedTruncMatrix g q e) = ⨅ v, (Λ v).comap2 (truncInvSymPow (g v) (q v) e) :=
  ext2 fun _ => (mem_comap2.trans (mem_blockProduct _)).trans (Iff.symm mem_iInf_iff)

variable {g} (hg : ∀ v, (g v).det ≠ 0)
include hg

theorem map_stackedTrunc_le (e : ℕ) : (𝔟.b e).map (stackedTruncMatrix g q e) ≤ sigmaSub q fun v => 𝔟.jets (g v) (q v) :=
  map_le_blockProduct _ fun v => (map_jet_eq_comap_map_trunc (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).comap2 (symPowMatrix (g v) e)).map (trunc K (q v) e)) e)

theorem exactComap_linearFormProduct : ExactPolynomialComap 𝔟.b (∏ v, linearForm (g v) 0 ^ q v) (∑ v, q v) :=
  ExactPolynomialComap.abelianProd _ fun v => (ExactPolynomialComap.ratio_scalar_descends 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)

theorem linearFormProduct_ne_zero : ∏ v, linearForm (g v) 0 ^ q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (coeff · 1) h
    have h₁ := congrArg (coeff · 0) h
    simp only [linearForm, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]

variable (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0)
include pairwise_first_rows_independent

theorem dim_inf_comap_sub_eq (e : ℕ) (T : M.Sub (Σ v, Fin (q v))) :
    size2 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap2 (stackedTruncMatrix g q _)) - size2 (𝔟.b e) =
      size2 (M := M) ((𝔟.b (e + ∑ v, q v)).map (stackedTruncMatrix g q _) ⊓ T) := by
  have hTruncAux := exactComap_linearFormProduct 𝔟 q hg
  have hTruncKernel : comap2 (stackedTruncMatrix g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ :=
      (distinct_chart_jet_matrix g hg pairwise_first_rows_independent q e).2
  have htop : (T.comap2 (stackedTruncMatrix g q (e + ∑ v, q v))).comap2 (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _) = ⊤ :=
    top_unique (map_le_iff_le_comap2.1 (hTruncKernel.ge.trans (comap_mono2 _ bot_le)))
  rw [dim_eq_map_add_comap_of_exact (comap_multMatrix_bot (linearFormProduct_ne_zero q hg) e _ hTruncAux.deg) hTruncKernel,
      map_inf_comap, comap_inf2, htop,
    inf_top_eq, hTruncAux.comap_eq e _ rfl, add_sub_cancel_right]

theorem tendsto_dim_distinct_jet_constraints (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => size2 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap2 (truncInvSymPow (g v) (q v) _)) -
      size2 (𝔟.b e)) atTop (𝓝 (∑ v, size2 (M := M) (𝔟.jets (g v) (q v) ⊓ Λ v))) := by
  set T := sigmaSub q fun v => 𝔟.jets (g v) (q v) with hT
  set I : ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (stackedTruncMatrix g q _) with hI
  have hle : ∀ e, I e ≤ T := fun e => map_stackedTrunc_le 𝔟 q hg _
  have hlim : Tendsto (fun e => size2 (I e)) atTop (𝓝 (size2 T)) := by
    have h := tendsto_value_shift_sub 𝔟 (∑ v, q v)
    simp only [hT, dim_sigmaSub, val_jet _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using dim_inf_comap_sub_eq 𝔟 q hg pairwise_first_rows_independent e ⊤
  simp only [← comap_sigmaSub_stacked, dim_inf_comap_sub_eq 𝔟 q hg pairwise_first_rows_independent]
  rw [← dim_sigmaSub, show (sigmaSub q fun v => 𝔟.jets (g v) (q v) ⊓ Λ v) = T ⊓ sigmaSub q Λ from
    (blockProduct_inf_blockProduct _ _ _).symm]
  have hDimDiffTendsto : Tendsto (fun e => size2 (M := M) (T ⊓ sigmaSub q Λ) - (size2 T - size2 (I e))) atTop
      (𝓝 (size2 (M := M) (T ⊓ sigmaSub q Λ))) := by
    simpa using (hlim.const_sub (size2 T)).const_sub (size2 (M := M) (T ⊓ sigmaSub q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hDimDiffTendsto tendsto_const_nhds (fun e => ?_) fun e =>
    dim_mono (inf_le_inf_right _ (hle e))
  have h := ValuedLattice.val_inf_sub_le_of_le (L := M.Sub _) (sigmaSub q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h

end PolynomialTruncation
end LocalModels
end AuxiliaryTheory
