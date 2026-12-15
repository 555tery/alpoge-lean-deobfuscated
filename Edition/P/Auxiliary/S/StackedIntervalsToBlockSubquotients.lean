/- Reading edition
Assembles interval submodules into block subquotients and constructs a
dimension-preserving homomorphism from stacked intervals that recovers the graded map.
-/

module

public import P.Auxiliary.I.IntervalLiftsAndGradedIntersections

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace BlockSubquotient
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel MetricCone
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.DescendingFlag)

def blockOfSubmodules (Y : Fin C.n → M.Sub ι) : C.inducedMap.Sub ι :=
    StrictMeasuredSystem.upper_companion C.product_succ_le_product_castSucc (rel_ne_top _ _) (matrixBlock Y)

theorem lift_blockOfSubmodules {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (blockOfSubmodules C Y) = matrixBlock Y :=
  (StrictMeasuredSystem.lift_project _).trans (by
    rw [stack_power_eq_matrix_block, stack_power_eq_matrix_block, inf_eq_left.2 (matrix_block_mono ha),
        sup_eq_left.2 (matrix_block_mono hb)])

theorem lift_map3 (t : Matrix κ ι R) (X : C.inducedMap.Sub ι) : lift C (X.map t) =
    (lift C X).map (kroneckerIdentity _ t) ⊔ matrixBlock fun j : Fin C.n => (C.c j.succ).pow κ :=
  (lift_map2 t X).trans (congrArg _ (stack_power_eq_matrix_block _))

theorem lift_comap2 (t : Matrix κ ι R) (X : C.inducedMap.Sub κ) : lift C (X.comap2 t) =
    (lift C X).comap2 (kroneckerIdentity _ t) ⊓ matrixBlock fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (lift_comap t X).trans (congrArg _ (stack_power_eq_matrix_block _))

abbrev componentInterval (j : Fin C.n) : FiniteRankModel.{u} R := M.interval _ _ (combined_span_mono C j)

def assemble3 (S : ∀ j, (componentInterval C j).Sub ι) : C.inducedMap.Sub ι := blockOfSubmodules C fun j => four_point_height_bound (S j)

theorem lift_assemble (S : ∀ j, (componentInterval C j).Sub ι) : lift C (assemble3 C S) = matrixBlock fun j =>
    four_point_height_bound (S j) :=
  lift_blockOfSubmodules C (fun j => lower_pow_le_interval_lift (S j)) fun j => interval_lift_le_upper_pow (S j)

theorem assemble_inf (S T : ∀ j, (componentInterval C j).Sub ι) : assemble3 C (S ⊓ T) = assemble3 C S ⊓ assemble3 C T :=
  lift_injective3 (by simp only [lift_inf3, lift_assemble, Pi.inf_apply, above_inf, matrix_block_inf])

theorem assemble_sup (S T : ∀ j, (componentInterval C j).Sub ι) : assemble3 C (S ⊔ T) = assemble3 C S ⊔ assemble3 C T :=
  lift_injective3 (by simp only [lift_sup2, lift_assemble, Pi.sup_apply, above_sup, matrix_block_sup])

theorem assemble_top : assemble3 C (⊤ : ∀ j, (componentInterval C j).Sub ι) = ⊤ :=
  lift_injective3 (by simp only [lift_top3, lift_assemble, Pi.top_apply, above_top])

theorem assemble_bot : assemble3 C (⊥ : ∀ j, (componentInterval C j).Sub ι) = ⊥ :=
  lift_injective3 (by simp only [lift_bot2, lift_assemble, Pi.bot_apply, above_bot])

theorem assemble_map (t : Matrix κ ι R) (S : ∀ j, (componentInterval C j).Sub ι) :
    assemble3 C (fun j => (S j).map t) = (assemble3 C S).map t :=
  lift_injective3 (by simp only [lift_map3, lift_assemble, interval_lift_map, matrix_block_sup, matrix_block_map])

theorem assemble_comap (t : Matrix κ ι R) (S : ∀ j, (componentInterval C j).Sub κ) :
    assemble3 C (fun j => (S j).comap2 t) = (assemble3 C S).comap2 t :=
  lift_injective3 (by simp only [lift_comap2, lift_assemble, interval_lift_comap, matrix_block_inf, matrix_block_comap])

theorem dim_assemble (S : ∀ j, (componentInterval C j).Sub ι) : size2 (assemble3 C S) = ∑ j, size2 (S j) := by
  simp only [dimension_of_lift_eq_block C (lift_assemble C S), dimension_eq_lift_sub_lower]

theorem assemble_intervalMap (S : M.Sub ι) : assemble3 C (fun j => intervalMap (combined_span_mono C j) ι S) = C.gradedMap ι S :=
  lift_injective3 (by simp only [lift_assemble, interval_lift_interval_map, lift_eq_graded_piece_image]; rfl)

theorem exists_hom_of_stack_operations {J : Type} {P : J → SubmoduleModel.{u} R} {N : SubmoduleModel.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.comap2 t (S j)) = (ψ κ S).comap2 t) :
    ∃ φ : (SubmoduleModel.stack P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (piSub S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (piComponent A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (piComponent_piSub S)⟩
  · rw [← sup, ← piSub_piComponent A, ← piSub_piComponent B, ← piSub_sup]; simp only [piComponent_piSub]
  · dsimp only
    rw [← inf, ← piSub_piComponent A, ← piSub_piComponent B, ← piSub_inf]; simp only [piComponent_piSub]
  · dsimp only
    rw [← piSub_top, piComponent_piSub, top]
  · dsimp only
    rw [← piSub_bot, piComponent_piSub, bot]
  · change ψ _ (piComponent (A.map t)) = (ψ _ (piComponent A)).map t
    rw [← map, ← piSub_piComponent A, ← piSub_map]; simp only [piComponent_piSub]
  · change ψ _ (piComponent (A.comap2 t)) = (ψ _ (piComponent A)).comap2 t
    rw [← comap, ← piSub_piComponent A, ← piSub_comap]; simp only [piComponent_piSub]

theorem dim_stack_eq_sum {J : Type} [Fintype J] {P : J → FiniteRankModel.{u} R} (A : (FiniteRankModel.stack P).Sub ι) :
    size2 A = ∑ j, size2 (M := P j) (piComponent A j) := by
  have bot : piComponent (N := fun j => (P j).toSubmoduleModel) (⊥ : (FiniteRankModel.stack P).Sub ι) = ⊥ :=
    (congrArg piComponent piSub_bot.symm).trans (piComponent_piSub _)
  refine (ENNReal.toReal_sum fun j _ => rel_ne_top _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (piComponent A j) B).toReal) (congrFun bot j)

theorem exists_chain_product_iso : ∃ φ : (FiniteRankModel.stack fun j =>
    M.interval _ _ (combined_span_mono C j)).toSubmoduleModel.Hom C.inducedMap.toSubmoduleModel, PreservesDim φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (piSub fun j => intervalMap (combined_span_mono C j) ι S) = C.gradedMap ι S := by
  obtain ⟨φ, hφ⟩ := exists_hom_of_stack_operations (P := fun j => (componentInterval C j).toSubmoduleModel) (N :=
      C.inducedMap.toSubmoduleModel) (fun ι _ => assemble3 C)
    (fun _ _ => assemble_inf C) (fun _ _ => assemble_sup C) (fun _ _ => assemble_top C) (fun _ _ => assemble_bot C)
    (fun _ _ _ _ => assemble_map C) fun _ _ _ _ => assemble_comap C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (assemble_intervalMap C S)⟩
  have e : φ.app ι A = assemble3 C (piComponent A) := (congrArg _ (piSub_piComponent A).symm).trans (hφ ι _)
  exact (congrArg size2 e).trans ((dim_assemble C _).trans (dim_stack_eq_sum A).symm)
end BlockSubquotient

end AuxiliaryTheory
