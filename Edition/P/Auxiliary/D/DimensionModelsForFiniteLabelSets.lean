/- Reading edition
Shows that matrix spans commute with morphisms and products, then realizes graded ranks on
finite label sets as relative values in a dimension theory.
-/

module

public import P.Auxiliary.E.ExtendingGradedRankToTopLabels

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GradedRankModels
open SubmoduleModel SubmoduleModel.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem span_one_eq_pow [DecidableEq ρ] (V : M.Sub Unit) : span_bounded_elements_eq_top (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hx
    exact mem_step_iff_fixed.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => mapVector (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine mem_vectorImage.2 ⟨x i, mem_step_iff_fixed.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem span_from_cols_one_eq_sup_pow [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    span_bounded_elements_eq_top (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ =>
        V) = span_bounded_elements_eq_top v U ⊔ V.pow ρ := by
  rw [← span_one_eq_pow, span_bounded_elements_eq_top, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem app_span {N : SubmoduleModel.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (span_bounded_elements_eq_top v U) = span_bounded_elements_eq_top v fun i => ψ.app Unit (U i) := by
  simp only [span_bounded_elements_eq_top, map_finset_sup, Function.comp_def, ψ.app_vectorImage]

variable {I : Type} {N : I → SubmoduleModel.{u} R}

private theorem eq_pi_sub_of_projections {A : (stack N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (stack N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (piSub S) = S p) → π.app ρ A = S p) :
    A = piSub S := by
  obtain ⟨S', rfl⟩ := piSub_bijective.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := exists_projection_hom (N := N) p
  rw [← h p π hπ, hπ]

theorem span_pi_sub (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    span_bounded_elements_eq_top v (fun i => piSub fun p => U p i) = piSub fun p => span_bounded_elements_eq_top v (U p) :=
  eq_pi_sub_of_projections fun p π hπ => by simp only [app_span, hπ]

theorem pi_sub_pow (V : ∀ p, (N p).Sub Unit) : (piSub V).pow ρ = piSub fun p => (V p).pow ρ :=
  eq_pi_sub_of_projections fun p π hπ => by simp only [π.app_pow, hπ]
end Span

variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem exists_model_at_tower_stage (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteRankModel.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, ImportedBelow 𝓛 (l i)) →
      FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (extendedGradedRank τ 𝓛 n).exists_surjective_strict_of_complete
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l hlMem hl => ?_⟩
  rw [← rank_eq_original_of_below τ 𝓛 n hlMem hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [FiniteRankModel.iSup_val, span_bounded_elements_eq_top, val_finset_sup, Finset.sup_univ_eq_iSup]

theorem exists_model_realizing_rank (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteRankModel.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (span_bounded_elements_eq_top v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := exists_model_at_tower_stage τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have hLatticeIneq : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      FiniteRankModel.size2 (M := M) (span_bounded_elements_eq_top v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← span_from_cols_one_eq_sup_pow, ← τ.rank_append_shifted_identity φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := hLatticeIneq (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [span_bounded_elements_eq_top, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.rank_empty_columns, zero_add] at empty
  rw [FiniteRankModel.rel_eq_ofReal, ValuedLattice.rel_eq_val_sup_sub, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, empty]
  exact congrArg _ (sub_eq_of_eq_add (hLatticeIneq v l hl))

end AuxiliaryTheory.GradedRankModels
