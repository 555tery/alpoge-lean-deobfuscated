/- Reading edition
Defines coordinate selection matrices and uses their identities to describe submodule
images, preimages, block sums, and stacks as intersections of coordinate preimages.
-/

module

public import P.Auxiliary.S.SubmoduleMembershipAndMatrixActions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

open Classical in
def coordinateMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem coordinateMatrix_map {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (coordinateMatrix R f).map φ = coordinateMatrix S f := by
  ext k i; simp only [coordinateMatrix, Matrix.map_apply]; split_ifs <;> simp
theorem coordinateMatrix_mul {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    coordinateMatrix R f * t = t.submatrix f id := by
  classical
  ext k m; simp [coordinateMatrix, Matrix.mul_apply]
theorem coordinateMatrix_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : coordinateMatrix R f * (coordinateMatrix R f).transpose = 1 := by
  ext k m; simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, hf.eq_iff]
theorem sum_block_projection_eq_one (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (coordinateMatrix R fun i : ι => (i, j)).transpose * coordinateMatrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem sum_coordinate_projection_eq_one (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (coordinateMatrix R fun _ : Unit => j).transpose * coordinateMatrix R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply, @eq_comm _ i']

section GroupAction2
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem coordinateMatrix_action (f : κ → ι) (x : ι → W) : act2 W (coordinateMatrix R f) x = fun k => x (f k) := by
  classical
  funext k; simp [arithmeticAction_apply, coordinateMatrix]
end GroupAction2

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, mem_inf2, ih]

theorem map_comap_le2 (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).map t ≤ B := map_le_iff_le_comap3.2 le_rfl
theorem le_comap_map2 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap2 t := map_le_iff_le_comap3.1 le_rfl
theorem map_inf_le2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_mono2 t inf_le_left) (map_mono2 t inf_le_right)
theorem map_smul_matrix_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [arithmeticAction_smul_apply, map_smul]⟩
theorem comap_bot_of_leftInverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap2 t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => mem_bot2.2 <| by
    rw [← arithmeticAction_one_apply (R := R) x, ← h, arithmeticAction_mul_apply, mem_bot2.1 (mem_comap2.1 hx), LinearMap.map_zero]
theorem map_top_of_rightInverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨act2 M.W s y, mem_top2 _, by rw [← arithmeticAction_mul_apply, h, arithmeticAction_one_apply]⟩
theorem map_eq_inf_comap_of_leftInverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap2 (1 - t * s) ⊥ ⊓ A.comap2 s := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_inf2, mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_one_apply,
      arithmeticAction_mul_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← arithmeticAction_mul_apply s, h, arithmeticAction_one_apply]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem mem_comap_coordinateMatrix {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap2 (coordinateMatrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [mem_comap2, coordinateMatrix_action]

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_step_iff_fixed.2 fun k => ?_
  have : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticAction_apply]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (mem_step_iff_fixed.1 hx i)
theorem map_pow2 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (map_pow_le t U) <| by
    rw [← map_one2 (pow κ U), ← h, ← map_map2]
    exact map_mono2 t (map_pow_le s U)
theorem pow_unit (U : M.Sub Unit) : pow Unit U = U :=
  ext2 fun x => by rw [mem_step_iff_fixed]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_blockSum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.blockSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).blockSum (A'.map t') := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_prod2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem map_blockSum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.blockSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_prod2, mem_sup2, arithmeticAction_fromCols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem stack_eq_inf_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    stack A = Finset.univ.inf fun j => (A j).comap2 (coordinateMatrix R fun i => (i, j)) :=
  ext2 fun x => by simp only [mem_pi2, mem_finset_inf, mem_comap2, Finset.mem_univ, forall_true_left, coordinateMatrix_action]
theorem inf_comap_le_of_sum_eq_one [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap2 (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, act2 M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, act2 M.W (I j) (act2 M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [arithmeticAction_zero_apply]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, arithmeticAction_add_apply, arithmeticAction_mul_apply, ih]
  rw [← arithmeticAction_one_apply (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, mem_finset_inf.1 hx j hj, rfl⟩
theorem map_coordinate_le_stack {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateMatrix R fun i => (i, j)).transpose ≤ stack A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_pi2.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [arithmeticAction_apply, coordinateMatrix, h] using hx
  · simp only [arithmeticAction_apply, coordinateMatrix, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem map_coordinate_le_inf_comap (U : ι → M.Sub Unit) (j : ι) : (U j).map (coordinateMatrix R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap2 (coordinateMatrix R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine mem_finset_inf.2 fun j' _ => mem_comap_coordinateMatrix.2 ?_
  by_cases h : j' = j
  · simpa [arithmeticAction_apply, coordinateMatrix, h] using hx
  · simp only [arithmeticAction_apply, coordinateMatrix, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end SubmoduleModel.Sub

end AuxiliaryTheory
