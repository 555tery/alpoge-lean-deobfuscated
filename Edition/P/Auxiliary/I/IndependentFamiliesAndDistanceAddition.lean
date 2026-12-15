/- Reading edition
Defines independence by multiplicativity of values on row and column constraints, then
derives a convolution identity and a squared distance formula under a degree equality.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
public import P.Auxiliary.S.SubmoduleExpressionNormalForms
import P.Auxiliary.I.IndependentSublatticeJointMeasures
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds
import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure SubmoduleModel.Closed2 {M : SubmoduleModel.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap2 t ∈ 𝒲 ι
theorem SubmoduleModel.closed_generated {M : SubmoduleModel.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleModel.Closed2 fun ι _ => {S | SubmoduleModel.Generated 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem FiniteRankModel.closed_generatedFamily {M : FiniteRankModel.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleModel.Closed2 fun ι _ => M.approxClosure 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.approxClosure 𝒰 ι ↔ ∃ B, (M.closureInclusion 𝒰).app ι B = A :=
    (M.mem_range_closureInclusion_iff 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, SubmoduleModel.Hom.app_bot _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleModel.Hom.app_inf _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, SubmoduleModel.Hom.app_sup _ A B⟩
  · exact lift.2 ⟨_, SubmoduleModel.Hom.mapComm _ t A⟩
  · exact lift.2 ⟨_, SubmoduleModel.Hom.comapComm _ t A⟩

namespace SubmoduleModel.Closed2
variable {M : SubmoduleModel.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleModel.Closed2 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem stack {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    SubmoduleModel.Sub.stack A ∈ 𝒲 (ι × J) := by
  rw [SubmoduleModel.Sub.pi_eq_finset_inf_comap]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def unitSublattice : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SubmoduleModel.Closed2

namespace SubmoduleModel.Sub
variable {M : SubmoduleModel.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem mem_tensor {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi2 (mem_comap2.trans ?_)
  rw [arithmeticAction_of_selection_entries Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi2
open Classical in
theorem tensor_swap_eq_comap (S : M.Sub ι) (T : M.Sub κ) :
    T.vectorTimesRow S = (S.vectorTimesRow T).comap2 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  ext2 fun x => by
    refine Iff.trans ?_ mem_comap2.symm
    rw [arithmeticAction_of_selection_entries Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_tensor.trans (and_comm.trans (mem_tensor (x := fun k => x k.swap)).symm)
open Classical in
theorem tensor_unit_eq_comap (S : M.Sub ι) (U : M.Sub Unit) :
    S.vectorTimesRow U = (S ⊓ U.pow ι).comap2 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  ext2 fun x => by
    refine Iff.trans ?_ mem_comap2.symm
    rw [arithmeticAction_of_selection_entries (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact mem_tensor.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (mem_step_iff_fixed (x := fun i => x (i, ()))).symm)

private theorem pi_inf_const (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (stack fun i => V i ⊓ U) = stack V ⊓ U.pow (Unit × κ) :=
  ext2 fun x => by
    simp only [mem_inf2, mem_pi2, mem_step_iff_fixed, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end SubmoduleModel.Sub

namespace FiniteRankModel
variable {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem val_comap_permutation (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : size2 (M := M) (X.comap2 t) = size2 X := by
  have hMapEq : (X.comap2 t).map t = X := SubmoduleModel.Sub.ext2 fun y => by
    simp only [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_of_selection_entries e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.comap2 t ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := bot_unique fun x hx => SubmoduleModel.Sub.mem_bot2.2 <| by
    have := SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_comap2.1 hx.2)
    rw [arithmeticAction_of_selection_entries e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [dim_eq_map_add_ker t, hMapEq, ker, dim_bot, add_zero]
open Classical in
private theorem val_tensor_comm (S : M.Sub ι) (T : M.Sub κ) : size2 (M := M) (T.vectorTimesRow S) = size2 (M := M) (S.vectorTimesRow T) := by
  rw [SubmoduleModel.Sub.tensor_swap_eq_comap]
  exact val_comap_permutation (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem val_tensor_unit (S : M.Sub ι) (U : M.Sub Unit) :
    size2 (M := M) (S.vectorTimesRow U) = size2 (M := M) (S ⊓ U.pow ι) := by
  rw [SubmoduleModel.Sub.tensor_unit_eq_comap]
  exact val_comap_permutation (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end FiniteRankModel

def FiniteRankModel.Indep (M : FiniteRankModel.{u} R) (𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ otherFamily κ,
    FiniteRankModel.size2 (M := M) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T

namespace FiniteRankModel.Indep
variable {M : FiniteRankModel.{u} R} {𝒲 otherFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 otherFamily) : M.Indep otherFamily 𝒲 := fun T hT S hS => by
  rw [val_tensor_comm, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 otherFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 otherFamily)
include h c c'
theorem val_inf_pow_eq_mul {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ otherFamily Unit) :
    FiniteRankModel.size2 (M := M) (S ⊓ U.pow ι) = FiniteRankModel.size2 S * FiniteRankModel.size2 U := by
  rw [← val_tensor_unit, h S hS U hU]
theorem matrixImage_inf_const (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ otherFamily Unit) : SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun i => V i ⊓ U) = SubmoduleModel.Sub.span_bounded_elements_eq_top v V ⊓ U.pow ι := by
  rw [SubmoduleModel.Sub.combine_eq_stack_map, SubmoduleModel.Sub.combine_eq_stack_map, SubmoduleModel.Sub.pi_inf_const]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.stack hV
  refine eq_of_le_of_dim_le (le_inf (SubmoduleModel.Sub.map_mono2 t inf_le_left)
    ((SubmoduleModel.Sub.map_mono2 t inf_le_right).trans (SubmoduleModel.Sub.map_pow_le t U))) ?_
  have h₁ := dim_eq_map_add_ker (M := M) t (SubmoduleModel.Sub.stack V ⊓ U.pow _)
  rw [inf_right_comm, h.val_inf_pow_eq_mul c c' hS hU, h.val_inf_pow_eq_mul c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    dim_eq_map_add_ker t (SubmoduleModel.Sub.stack V)] at h₁
  rw [h.val_inf_pow_eq_mul c c' (c.map t _ hS) hU]
  linarith
private theorem indep_unitSublattices : IndependentPair (L := M.Sub Unit) c.unitSublattice c'.unitSublattice :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [SubmoduleModel.Sub.pow_unit, val_eq_dim] using h.val_inf_pow_eq_mul c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.mass2 = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ otherFamily Unit)
include hm hy hz
theorem distribution_sum_eq_convolution (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit) :
    Filtration2.jointMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((Filtration2.jointMeasure y y').prod (Filtration2.jointMeasure z z')).map fun p => p.1 + p.2 :=
  (h.indep_unitSublattices c c').distribution_sum_eq_convolution hy hz hy' hz'
theorem dist_sum_sq_eq_add (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ otherFamily Unit)
    (h0 : y.mean2 = y'.mean2) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.indep_unitSublattices c c').dist_sum_sq_eq_add hy hz hy' hz' hm h0
end FiniteRankModel.Indep

theorem DisjointDimensionProduct.linear_independent_of_cover {N : Type} [SizedIndex N] [DecidableEq N] {K : Type} [Field K] {M : FiniteRankModel.{u} K}
    {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : DisjointDimensionProduct Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | SubmoduleModel.Generated (supportedSteps Q F I) ι S}) fun ι _ => {S | SubmoduleModel.Generated (supportedSteps Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end AuxiliaryTheory
