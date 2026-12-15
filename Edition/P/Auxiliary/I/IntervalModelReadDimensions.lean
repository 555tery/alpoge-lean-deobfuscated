/- Reading edition
Shows reading subspaces through an interval model commutes with span and jump
constructions and computes dimensions of the resulting column and row subspaces as tagged
rank values.
-/

module

public import P.Auxiliary.M.MatrixSubspaceProductsAndPresentations
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section NestedSubmodules
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B) (hBA : B ≤ A)
include hBA

theorem dim_read_eq_rel {S : M.toSubmoduleModel.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteRankModel.size2 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteRankModel.size2, ← W.read_pow_bot, W.rel_read_eq μ S _ hB hA le_rfl (pow_mono hBA)]

theorem read_map_vector_sup (v : μ → ℚ) {U : M.toSubmoduleModel.Sub Unit} (hU : U ≤ A) :
    W.read μ (mapVector v U ⊔ pow μ B) = mapVector v (W.read Unit (U ⊔ B)) := by
  have h := W.read_map (fun i (_ : Unit) => v i) (U ⊔ B) ((pow_unit B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (pow_unit A).ge)
  have e : mapVector v (U ⊔ B) ⊔ pow μ B = mapVector v U ⊔ pow μ B := by
    rw [map_vector_sup, sup_assoc, sup_eq_right.2 (map_vector_le_pow3 v B)]
  exact (congrArg _ e.symm).trans h

theorem read_sigma_sup (q : Matrix μ ι ℚ) {U : ι → M.toSubmoduleModel.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (span2 q U ⊔ pow μ B) = span2 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, mapVector (fun m => q m i) (U i) ≤ pow μ A := fun i => (map_vector_le_pow3 _ _).trans (pow_mono (hU i))
  unfold span2
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.read_pow_bot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.read_inf μ _ _ le_sup_right
      (sup_le (hle i) (pow_mono hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (pow_mono hBA)), ih,
      read_map_vector_sup W hBA _ (hU i)]

theorem read_inf_jump (p : Matrix κ μ ℚ) {K : κ → M.toSubmoduleModel.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ importedIteratedJumpAckermannBound p K) = importedIteratedJumpAckermannBound p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).comap2 fun _ m => p k m := fun k =>
    map_le_iff_le_comap3.1 ((map_pow_le _ B).trans ((pow_unit B).le.trans (hB k)))
  unfold importedIteratedJumpAckermannBound
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.read_pow_top μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf_eq μ _ _
      (le_inf (pow_mono hBA) (hle k)) inf_le_left (le_inf (pow_mono hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.read_comap _ _ ((pow_unit B).le.trans (hB k)) ((hA k).trans (pow_unit A).ge))
end NestedSubmodules

def level2 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section RelationData
variable {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) {c₀ : C} {r₀ : R}

theorem col_dominated_refl (u : C) : r.ColumnDominatedBy u u := fun _ _ _ _ => le_rfl
theorem row_dominated_refl (τ : R) : r.RowDominatedBy τ τ := fun _ _ _ _ => le_rfl

theorem rel_column_span_pow_eq_rank [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (span2 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, row_constraints_one_const2] at h

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem U_le_base_sup_K_of_col_dominated {u : C} (h : r.ColumnDominatedBy u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u,
    c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.U_le_sup_low_of_col_relation h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_le ρ (fun _ : Unit => k₀) ()) _)

theorem arith_action_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (span2 q (ρ.U ∘ a)).1) : (fun _ => act2 _ p x k) ∈ (ρ.high a).1 :=
  mem_step_iff_fixed.1 (map_pow_le p _ ⟨x, column_span_le_pow q (coordinate_le_high ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.ColumnDominatedBy (a i) c₀) (hb : ∀ k, r.RowDominatedBy (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem sigma_inf_le_jump :
    span2 q (ρ.U ∘ level2 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ importedIteratedJumpAckermannBound p (ρ.K ∘ level2 0 b) := fun x hx =>
  mem_product_iff.2 fun k => ρ.K_inf_high_le_of_row_relation (hb k) 0 (level2 0 a)
    ⟨mem_step_iff_fixed.1 (map_pow_le p _ ⟨x, hx.2, rfl⟩) k, arith_action_mem_high ρ _ q p k hx.1⟩

include hb in
theorem rank_mul_add_rel_eq [DecidableEq μ] :
    r.N (level2 0 b) (level2 0 a) (p * q) +
      ρ.M.rel (span2 q (ρ.U ∘ level2 0 a) ⊓ importedIteratedJumpAckermannBound p (ρ.K ∘ level2 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (level2 0 fun _ => r₀) (level2 0 a) q := by
  have h₀ := sigma_inf_le_jump ρ (a := a) hb q p
  rw [← ρ.rel_eq, show level2 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel_column_span_pow_eq_rank ρ,
    ← ρ.M.rel_refl (span2 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_refl]
  congr 1
  refine ρ.M.rel_eq_of_inf_eq (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem sigma_sup_inf_jump_eq :
    (span2 q (ρ.U ∘ level2 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ importedIteratedJumpAckermannBound p (fun k =>
        ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      span2 q (ρ.U ∘ level2 0 a) ⊓ importedIteratedJumpAckermannBound p (ρ.K ∘ level2 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ importedIteratedJumpAckermannBound p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_product_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_step_iff_fixed.1 (map_pow_le p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine ext2 fun x => and_congr_right fun hx => mem_product_iff.trans (Iff.trans (forall_congr' fun k => ?_) mem_product_iff.symm)
  have hy := arith_action_mem_high ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => act2 _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup2.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.K_inf_high_le_of_row_relation (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (level2 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (level2 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (level2 0 a) :=
      Finset.sup_le fun i _ => coordinate_le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (level2 0 a)) (some i)
    have h₂ := coordinate_le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (level2 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (level2 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.U_le_sup_low_of_col_relation (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup2.1 (h₁ hy)
    refine mem_sup2.2 ⟨u, ⟨hu, ?_⟩, z, low_le ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (low_le ρ β false hz)

abbrev UnitIntervalModel (c₀ : C) (r₀ : R) := IntervalDimensionModel ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : UnitIntervalModel ρ c₀ r₀)

def commutant_bound_of_pow_sub (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def nsmul_eq_zero_of_mem_kernel (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem col_read_base_eq_top : commutant_bound_of_pow_sub W c₀ = ⊤ := by rw [commutant_bound_of_pow_sub, ← W.read_pow_top Unit, pow_unit]

theorem row_read_base_eq_bot : nsmul_eq_zero_of_mem_kernel W r₀ = ⊥ :=
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (pow_unit _).symm)).trans (W.read_pow_bot Unit)

include ha hb in
theorem dim_sigma_inf_jump_eq_rank :
    FiniteRankModel.size2 (M := W.N) (span2 q (fun i => commutant_bound_of_pow_sub W (a i)) ⊓
        importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k)) =
      r.N (level2 0 fun _ => r₀) (level2 0 a) q - r.N (level2 0 b) (level2 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ level2 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => U_le_base_sup_K_of_col_dominated ρ (ha i) 0 _
  have hX := sup_le (column_span_le_pow q hU) (pow_mono le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ importedIteratedJumpAckermannBound p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_product_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_step_iff_fixed.1 (map_pow_le p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_sigma_sup W le_sup_right q hU
  have h₂ := read_inf_jump W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := rank_mul_add_rel_eq ρ (a := a) hb q p
  unfold commutant_bound_of_pow_sub nsmul_eq_zero_of_mem_kernel
  erw [← h₁]
  rw [← h₂, ← W.read_inf_eq μ _ _ le_sup_right hX (le_inf (pow_mono le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, sigma_sup_inf_jump_eq ρ ha hb, dim_read_eq_rel W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_sup_left, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem dim_sigma_col_read_eq_rank : FiniteRankModel.size2 (M := W.N) (span2 q fun i =>
    commutant_bound_of_pow_sub W (a i)) = r.N (level2 0 fun _ => r₀) (level2 0 a) q := by
  have h := dim_sigma_inf_jump_eq_rank (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [cutOut_of_isEmpty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem dim_jump_row_read_eq_rank [DecidableEq μ] : FiniteRankModel.size2 (M :=
    W.N) (importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k)) =
    r.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (level2 0 b) (level2 0 fun _ => c₀) p := by
  have h := dim_sigma_inf_jump_eq_rank (a := fun _ : μ => c₀) (fun _ => col_dominated_refl c₀) hb 1 p W
  rwa [col_read_base_eq_top, span_one, row_constraints_one_const2, pow_top, top_inf_eq, Matrix.mul_one] at h
end RelationData

end AuxiliaryTheory.PlanarValuation.ProductRank
