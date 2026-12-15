/- Reading edition
Defines embeddings of a system into tuples lying in a fixed subspace with dimensions
scaled by a constant, constructs one from the quotient by the zero subspace, and proves
lift and dimension bounds.
-/

module

public import P.CoordinateModels.G.GradedProjectionsAndIntervalActions

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {κ : Type} [Fintype κ]

structure ScaledEmbedding (A : M.Sub κ) (c : ℝ) where
  N : FiniteRankModel.{0} K
  rep : N.toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W)
  inj : Function.Injective rep
  rep_mem : ∀ y, rep y ∈ A.1
  lift : M.Sub Unit → N.Sub Unit
  mem_lift : ∀ S y, y ∈ (lift S).1 ↔ ∀ k, (fun _ : Unit => rep (y ()) k) ∈ S.1
  dim_lift : ∀ S, size2 (lift S) = c * size2 (S.pow κ ⊓ A)
  op : ∀ t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra, A.mapEndMatrix t ≤ A →
      ∃ g : N.toSubmoduleModel.endomorphismAlgebra, ∀ y, rep (g.1 y) = endMatrixAction t (rep y)

section Construction
variable (A : M.Sub κ)

abbrev subspaceSystem : FiniteRankModel.{0} K := M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A ⊥ bot_le (rel_ne_top _ _)

def subspaceRep : (subspaceSystem A).toSubmoduleModel.W →ₗ[K] (κ → M.toSubmoduleModel.W) :=
  ((⊥ : M.Sub κ).1.comap A.1.subtype).liftQ A.1.subtype fun _ hx => hx

theorem exists_mk_eq (y : (subspaceSystem A).toSubmoduleModel.W) : ∃ x : A.1, Submodule.Quotient.mk x = y :=
  Submodule.Quotient.mk_surjective _ y

theorem subspace_rep_injective : Function.Injective (subspaceRep A) := fun y y' e => by
  obtain ⟨x, rfl⟩ := exists_mk_eq A y
  obtain ⟨x', rfl⟩ := exists_mk_eq A y'
  exact congrArg _ (Subtype.ext e)

def subspaceLift (S : M.Sub Unit) : (subspaceSystem A).Sub Unit := StrictMeasuredSystem.upper_companion bot_le
    (rel_ne_top _ _) ((S.pow κ).rowProductSubmodule Unit)

theorem lift_subspace_lift_eq (S : M.Sub Unit) : StrictMeasuredSystem.lift (subspaceLift A S) =
    (S.pow κ ⊓ A).rowProductSubmodule Unit := by
  have bot : (⊥ : M.Sub κ).rowProductSubmodule Unit ≤ (S.pow κ).rowProductSubmodule Unit ⊓ A.rowProductSubmodule Unit := fun x hx =>
    ⟨Sub.mem_product_iff.2 fun i => (bot_le : ⊥ ≤ S.pow κ) (Sub.mem_product_iff.1 hx i),
      Sub.mem_product_iff.2 fun i => (bot_le : ⊥ ≤ A) (Sub.mem_product_iff.1 hx i)⟩
  rw [subspaceLift, StrictMeasuredSystem.lift_project, sup_eq_left.2 bot]
  exact Sub.ext fun x => by simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_product_iff, forall_and]

theorem mem_subspace_lift_iff (S : M.Sub Unit) (y : Unit → (subspaceSystem A).toSubmoduleModel.W) :
    y ∈ (subspaceLift A S).1 ↔ ∀ k, (fun _ : Unit => subspaceRep A (y ()) k) ∈ S.1 := by
  obtain ⟨x, hx⟩ := exists_mk_eq A (y ())
  obtain rfl : (fun _ => Submodule.Quotient.mk x) = y := funext fun _ => hx
  have above : (fun _ => Submodule.Quotient.mk x) ∈ (subspaceLift A S).1 ↔
      (fun q : Unit × κ => x.1 q.2) ∈ (StrictMeasuredSystem.lift (subspaceLift A S)).1 := ⟨fun h => ⟨fun _ => x.2, h⟩, fun h => h.2⟩
  refine above.trans ?_
  rw [lift_subspace_lift_eq, Sub.mem_product_iff]
  exact ⟨fun h => Sub.mem_step_iff_fixed.1 (h ()).1, fun h _ => ⟨Sub.mem_step_iff_fixed.2 h, x.2⟩⟩

theorem dim_subspace_lift (S : M.Sub Unit) : size2 (subspaceLift A S) = size2 (S.pow κ ⊓ A) := by
  rw [StrictMeasuredSystem.dimension_eq_rel_lift_bot, lift_subspace_lift_eq, M.rel_replicate, size2]
  simp

theorem exists_op_of_invariant (t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra) (ht : A.mapEndMatrix t ≤ A) :
    ∃ g : (subspaceSystem A).toSubmoduleModel.endomorphismAlgebra, ∀ y, subspaceRep A (g.1 y) = endMatrixAction t (subspaceRep A y) := by
  have bot : (⊥ : M.Sub κ).mapEndMatrix t ≤ ⊥ := (Submodule.map_bot (endMatrixAction t)).le
  obtain ⟨g, hg⟩ := exists_induced_quotient_matrix_map bot_le t ht bot
  refine ⟨g, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_mk_eq A y
  exact congrArg (subspaceRep A) (hg x)

theorem scaled_embedding_nonempty (c : ℝ≥0) (hc : c ≠ 0) : Nonempty (ScaledEmbedding A c) :=
  ⟨{ N := (subspaceSystem A).rescale2 c hc
     rep := subspaceRep A
     inj := subspace_rep_injective A
     rep_mem y := by
       obtain ⟨x, rfl⟩ := exists_mk_eq A y
       exact x.2
     lift := subspaceLift A
     mem_lift := mem_subspace_lift_iff A
     dim_lift S := (dimension_rescale _ c hc _).trans (congrArg _ (dim_subspace_lift A S))
     op := exists_op_of_invariant A }⟩
end Construction

namespace ScaledEmbedding
variable {A : M.Sub κ} {c : ℝ} (Z : ScaledEmbedding A c)

theorem lift_inf3 (S S' : M.Sub Unit) : Z.lift (S ⊓ S') = Z.lift S ⊓ Z.lift S' :=
  Sub.ext fun y => by simp only [Sub.val_inf, Submodule.mem_inf, Z.mem_lift, forall_and]

theorem lift_top3 : Z.lift ⊤ = ⊤ := top_unique fun y _ => (Z.mem_lift ⊤ y).2 fun _ => trivial

theorem endo_ext_of_rep {g g' : Z.N.toSubmoduleModel.endomorphismAlgebra} (h : ∀ y, Z.rep (g.1 y) = Z.rep (g'.1 y)) : g = g' :=
  Subtype.ext (LinearMap.ext fun y => Z.inj (h y))

theorem dim_lift_le_measure_add (hc : 0 ≤ c) (S : M.Sub Unit) : size2 (Z.lift S) ≤ c * (Fintype.card κ * size2 S) := by
  rw [Z.dim_lift, ← dim_pow]
  exact mul_le_mul_of_nonneg_left (dim_strictMono.monotone inf_le_left) hc

theorem measure_le_dim_lift (hc : 0 ≤ c) {ι : Type} [Fintype ι] {f : ι → κ} (hf : Function.Injective f)
    (hA : ∀ x, (∀ k, k ∉ Set.range f → x k = 0) → x ∈ A.1) (S : M.Sub Unit) :
    c * (Fintype.card ι * size2 S) ≤ size2 (Z.lift S) := by
  have hPowLeMapInf : S.pow ι ≤ (S.pow κ ⊓ A).map (selectionMatrix K f) := fun x hx => by
    refine Sub.mem_map_reindex.2 ⟨Function.extend f x 0, ⟨Sub.mem_step_iff_fixed.2 fun k => ?_, hA _ fun k hk => ?_⟩,
      Function.extend_comp hf x 0⟩
    · by_cases hk : ∃ i, f i = k
      · obtain ⟨i, rfl⟩ := hk
        rw [hf.extend_apply]
        exact Sub.mem_step_iff_fixed.1 hx i
      · rw [Function.extend_apply' _ _ _ hk]
        exact S.1.zero_mem
    · exact Function.extend_apply' _ _ _ hk
  rw [Z.dim_lift, ← dim_pow]
  exact mul_le_mul_of_nonneg_left ((dim_strictMono.monotone hPowLeMapInf).trans (dim_map_le _ _)) hc
end ScaledEmbedding

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
