/- Reading edition
Uses rank agreement on integer column spans and approximation by generators to construct a
dimension-preserving lift compatible with intersections and integer matrix images.
-/

module

public import P.Auxiliary.I.IntegerMatrixSubmodulePresentations
public import P.Auxiliary.V.ValuedLatticeOfIntegralSaturations
public import P.AdditionalResults.S.SingleModuleReexportA

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace SubmodulePresentations
open SubmoduleModel SubmoduleModel.Sub Matrix Closed2

variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.isIntegralSaturated (V a))
include pure

theorem combine_mem {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (span_bounded_elements_eq_top v fun i => V (a i)) ∈ T.C ρ ∧ (span_bounded_elements_eq_top v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨matrixSpan_mem_closed v fun _ => (pure _).1, columnSpan_le_pow v fun _ => (pure _).2.1.trans (SubmoduleModel.Sub.pow_unit _).le⟩

omit pure in
theorem eval_eq_map_inf_kernel (d : MatrixPresentation A ι) : d.eval V = ((span_bounded_elements_eq_top d.v fun i =>
    V (d.a i)) ⊓ comap2 d.k ⊥).map d.p := by
  rw [MatrixPresentation.eval, castMatrix_int, castMatrix_int, castMatrix_int]

theorem eval_mem2 (d : MatrixPresentation A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := combine_mem pure d.v d.a
  rw [eval_eq_map_inf_kernel]
  exact ⟨T.mapMem _ _ (T.inf_comap _ _ h.1 _ (T.bot_mem' _)), map_le_pow_of_le _ (inf_le_left.trans h.2)⟩

theorem growthRate_saturated_eval_eq_sub (d : MatrixPresentation A ι) : T.growthRate (T.hom_isSaturated (d.eval V)) =
    T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := combine_mem pure d.v d.a
  have h₁ := growth_rate_saturation_rank_nullity d.k hX ho
  have h₂ := growth_rate_saturation_rank_nullity (fromRows d.k d.p) hX ho
  have h₃ := growth_rate_saturation_rank_nullity d.p (T.inf_comap d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← comap_fromRows_bot] at h₃
  rw [← map_combine, ← map_combine, eval_eq_map_inf_kernel]
  linarith

def saturatedEval (d : MatrixPresentation A ι) : IntegralSaturatedSub T ι := saturateSub (d.eval V)
    (eval_mem2 pure d).1 (eval_mem2 pure d).2

theorem saturatedEval_gen (a : A) : (saturatedEval pure (MatrixPresentation.gen a)).1 = V a := by
  change T.hom_isSaturated _ = _
  rw [MatrixPresentation.eval_gen, saturate_eq_of_integralSaturated (pure a)]

theorem saturatedEval_inf (d d' : MatrixPresentation A ι) : saturatedEval pure (d.inf2 d') =
    saturatedEval pure d ⊓ saturatedEval pure d' := by
  refine Subtype.ext ?_
  change T.hom_isSaturated _ = T.hom_isSaturated _ ⊓ T.hom_isSaturated _
  rw [MatrixPresentation.eval_inf, saturation_inf (eval_mem2 pure d).1 (eval_mem2 pure d).2 (eval_mem2 pure d').1 (eval_mem2 pure d').2]

theorem saturatedEval_map (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) : saturatedEval pure (d.map t) =
    saturatedMap t (saturatedEval pure d) := by
  refine Subtype.ext ?_
  change T.hom_isSaturated _ = T.hom_isSaturated (Sub.map t (T.hom_isSaturated _))
  rw [MatrixPresentation.eval_map2, castMatrix_int, saturation_map_saturation t (eval_mem2 pure d).1 (eval_mem2 pure d).2]
end

theorem valDist_map_le (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ValuedLattice.dist2 (S.map t : M.Sub κ) (S'.map t) ≤ ValuedLattice.dist2 S S' :=
  (le_add_of_nonneg_right (ValuedLattice.valDist_nonneg _ _)).trans (FiniteRankModel.dist_map_add_dist_kernel_le t S S')

theorem exists_val_preserving_lift (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.isIntegralSaturated (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.growthRate (T.hom_isSaturated (span_bounded_elements_eq_top v fun i => V (a i))) =
          FiniteRankModel.size2 (columnSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → IntegralSaturatedSub T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.growthRate (f ι S).1 = FiniteRankModel.size2 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intMatrixCast ℚ t)) = saturatedMap t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → IntegralSaturatedSub T ι → Prop := fun ι _ S X =>
    ∃ d : MatrixPresentation A ι, d.eval U = S ∧ saturatedEval pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.growthRate (T.hom_isSaturated (d.eval V)) = FiniteRankModel.size2 (M := M) (d.eval U)
    rw [growthRate_saturated_eval_eq_sub pure, MatrixPresentation.exists_dim_formula, rk, rk, columnSpan_eq_span_cast,
        columnSpan_eq_span_cast]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.inf2 d', MatrixPresentation.eval_inf U d d', saturatedEval_inf pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ ValuedLattice.valClosure {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, hBApprox⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := MatrixPresentation.exists_presentation_of_generated top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, hBApprox⟩
  choose f ext hLiftMap7 hLiftVal using fun (ι : Type) [Fintype ι] => ValuedLattice.reduction_baseChange (val_eq ι) (inf ι) (dense ι)
  have hDistNonexpansive : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), ValuedLattice.dist2 (f ι S) (f ι S') ≤
      ValuedLattice.dist2 S S' := fun ι _ =>
    ValuedLattice.valDist_map_le (Monotone.of_map_inf (hLiftVal ι)) (hLiftMap7 ι)
  refine ⟨f, fun a => ?_, hLiftMap7, hLiftVal, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨MatrixPresentation.gen a, MatrixPresentation.eval_gen U a, rfl⟩, saturatedEval_gen]
  · refine ValuedLattice.eq_of_agree_on_dense (dense ι) (fun _ _ => (hDistNonexpansive κ _ _).trans (valDist_map_le ..))
      (fun _ _ => (dist_saturatedMap_le ..).trans (hDistNonexpansive ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, MatrixPresentation.eval_map2 U t d, rfl⟩, saturatedEval_map]

end SubmodulePresentations
end AuxiliaryTheory
