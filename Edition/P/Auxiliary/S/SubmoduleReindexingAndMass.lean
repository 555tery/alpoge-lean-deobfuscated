/- Reading edition
Develops equivalence under coordinate reindexing, establishes arithmetic rules for block
sums and repeated copies, and proves mass invariance under injective matrix actions.
-/

module

public import P.Auxiliary.C.ConeInputCoordinateSubmodules

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace MassReindexing
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def EquivariantBasisChanges (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, perm_matrix e S = S'

theorem reindex_eq_of_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : perm_matrix e S = S' :=
  sub_ext fun x => (mem_reindex e S x).trans (h x)

theorem mem_iff_of_reindex_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : perm_matrix e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  rw [← h, mem_reindex]

theorem EquivariantBasisChanges.refl2 (S : A.M.Sub ι) : EquivariantBasisChanges S S := ⟨.refl ι, reindex_eq_of_mem_iff _ fun _ => Iff.rfl⟩

theorem EquivariantBasisChanges.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') :
    EquivariantBasisChanges S' S := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [← mem_iff_of_reindex_eq h]
  simp

theorem EquivariantBasisChanges.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h :
    EquivariantBasisChanges S S') (h' : EquivariantBasisChanges S' S'') :
    EquivariantBasisChanges S S'' := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.trans e', reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [← mem_iff_of_reindex_eq h', ← mem_iff_of_reindex_eq h]
  rfl

theorem EquivariantBasisChanges.blockSum2 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h :
    EquivariantBasisChanges S S') (h' : EquivariantBasisChanges T T') :
    EquivariantBasisChanges (blockSum2 S T) (blockSum2 S' T') := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', h'⟩ := h'
  refine ⟨e.sumCongr e', reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_blockSum, mem_blockSum, ← mem_iff_of_reindex_eq h', ← mem_iff_of_reindex_eq h]
  rfl

theorem EquivariantBasisChanges.replicate2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S')
    (n : ℕ) : EquivariantBasisChanges (replicate2 n S) (replicate2 n S') := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.prodCongr (.refl _), reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_pi2, mem_pi2]
  refine forall_congr' fun j => ?_
  rw [← mem_iff_of_reindex_eq h]
  rfl

theorem blockSum_comm_reindex (S : A.M.Sub ι) (T : A.M.Sub κ) : EquivariantBasisChanges (blockSum2 S T) (blockSum2 T S) :=
  ⟨Equiv.sumComm ι κ, reindex_eq_of_mem_iff _ fun x => by rw [mem_blockSum, mem_blockSum, and_comm]; rfl⟩

theorem blockSum_assoc_reindex (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    EquivariantBasisChanges (blockSum2 (blockSum2 S T) V) (blockSum2 S (blockSum2 T V)) :=
  ⟨Equiv.sumAssoc ι κ μ, reindex_eq_of_mem_iff _ fun x => by simp only [mem_blockSum, and_assoc]; rfl⟩

theorem blockSum_empty_right_reindex [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : EquivariantBasisChanges (blockSum2 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, reindex_eq_of_mem_iff _ fun x => ?_⟩
  rw [mem_blockSum, Subsingleton.elim (fun k => x (Equiv.sumEmpty ι κ (.inr k))) 0]
  exact and_iff_left T.1.zero_mem

theorem copies_blockSum_reindex (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    EquivariantBasisChanges (replicate2 n (blockSum2 S T)) (blockSum2 (replicate2 n S) (replicate2 n T)) :=
  ⟨Equiv.sumProdDistrib ι κ _, reindex_eq_of_mem_iff _ fun x => by simp only [mem_blockSum, mem_pi2, forall_and]; rfl⟩

theorem copies_sigmaTensor (n : ℕ) (U : ι → A.M.Sub Unit) :
    replicate2 n (LocalModels.productSub U) = LocalModels.productSub fun p : ι × Fin n => U p.1 :=
  sub_ext fun x => by
    simp only [mem_pi2, mem_sigmaTensor_iff, Prod.forall]
    exact forall_comm

theorem copies_copies_reindex (m n : ℕ) (S : A.M.Sub ι) : EquivariantBasisChanges (replicate2 m (replicate2 n S))
    (replicate2 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc _ _ _).trans ((Equiv.refl ι).prodCongr finProdFinEquiv), reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_pi2]
  rw [forall_comm, ← finProdFinEquiv.forall_congr_right, Prod.forall]
  rfl

def sumProdFinSuccEquiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem reindex_blockSum_stack_succ {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    perm_matrix (sumProdFinSuccEquiv ι n) (blockSum2 (S 0) (SubmoduleModel.Sub.stack fun j : Fin n =>
        S j.succ)) = SubmoduleModel.Sub.stack S :=
  reindex_eq_of_mem_iff _ fun x => by
    rw [mem_blockSum, mem_pi2, mem_pi2, Fin.forall_fin_succ]
    rfl

theorem blockSum_copies_reindex_succ (n : ℕ) (S : A.M.Sub ι) : EquivariantBasisChanges (blockSum2 S (replicate2 n S))
    (replicate2 (n + 1) S) :=
  ⟨sumProdFinSuccEquiv ι n, reindex_blockSum_stack_succ fun _ => S⟩

theorem mass_map_of_injective {t : Matrix κ ι ℚ} (ht : Function.Injective (act2 A.M.W t)) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (SubmoduleModel.Sub.map t S : A.M.Sub κ) = FiniteRankModel.size2 S := by
  have hk : S ⊓ SubmoduleModel.Sub.comap2 t ⊥ = ⊥ := sub_ext fun x => by
    rw [mem_inf2, mem_comap2, mem_bot2, mem_bot2, map_eq_zero_iff _ ht]
    exact and_iff_right_of_imp fun h => h ▸ S.1.zero_mem
  rw [FiniteRankModel.dim_eq_map_add_ker t S, hk, FiniteRankModel.dim_bot, add_zero]

theorem EquivariantBasisChanges.mass_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') :
    FiniteRankModel.size2 S = FiniteRankModel.size2 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (mass_map_of_injective (fun x y h => ?_) S).symm
  rw [arithmeticAction_permMatrix, arithmeticAction_permMatrix] at h
  ext i
  simpa using congrFun h (e i)

theorem mass_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : FiniteRankModel.size2 S = 0 := by
  have : S = ⊥ := sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [this, FiniteRankModel.dim_bot]

theorem mass_stack {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FiniteRankModel.size2 (SubmoduleModel.Sub.stack S : A.M.Sub (ι × Fin n)) = ∑ j, FiniteRankModel.size2 (S j) := by
  induction n with
  | zero => simp [mass_eq_zero_of_isEmpty]
  | succ n ih => rw [← EquivariantBasisChanges.mass_eq ⟨_, reindex_blockSum_stack_succ S⟩, FiniteRankModel.dim_sum, ih, Fin.sum_univ_succ]

theorem mass_copies (n : ℕ) (S : A.M.Sub ι) : FiniteRankModel.size2 (replicate2 n S) = n * FiniteRankModel.size2 S := by
  simp [mass_stack]

theorem rank_sigmaTensor (U : ι → A.M.Sub Unit) : FiniteRankModel.size2 (LocalModels.productSub U) = ∑ j,
    FiniteRankModel.size2 (U j) := by
  let e := (Fintype.equivFin ι).symm
  have : EquivariantBasisChanges (SubmoduleModel.Sub.stack (fun j => U (e j)) : A.M.Sub (Unit × Fin _)) (LocalModels.productSub U) :=
    ⟨(Equiv.uniqueProd _ _).trans e, reindex_eq_of_mem_iff _ fun x => by
      rw [mem_pi2, mem_sigmaTensor_iff, ← e.forall_congr_right]
      rfl⟩
  rw [← this.mass_eq, mass_stack, e.sum_comp fun j => FiniteRankModel.size2 (U j)]

theorem mass_flat_add_mass_complement (S : A.M.Sub (ι ⊕ κ)) : FiniteRankModel.size2 (flat S) +
    FiniteRankModel.size2 (sharp_inequalities_and_all_degrees S) = FiniteRankModel.size2 S := by
  have hk : S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊥ = commutant_bound_of_pow_sub (inclRight ι κ)
      (flat S) := sub_ext fun x => by
    rw [mem_inf2, mem_comap2, mem_bot2, mem_map2, arithmeticAction_fstProjection]
    constructor
    · rintro ⟨hx, h0⟩
      have e : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        ext (i | k)
        · exact (congrFun h0 i).symm
        · rfl
      exact ⟨fun k => x (.inr k), by rwa [mem_flat, e], by rwa [arithmeticAction_sndInclusion]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [arithmeticAction_sndInclusion]
      exact ⟨(mem_flat S y).1 hy, rfl⟩
  have hi : Function.Injective (act2 A.M.W (intMatrixCast ℚ (inclRight ι κ))) := fun x y h => by
    rw [arithmeticAction_sndInclusion, arithmeticAction_sndInclusion] at h
    ext k
    exact congrFun h (.inr k)
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (projLeft ι κ)) S, hk, mass_map_of_injective hi, add_comm]

omit [Fintype κ] in
theorem arithmeticAction_mul_apply (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    act2 A.M.W (s * t) x = act2 A.M.W s (act2 A.M.W t x) := by
  ext k
  simp only [arithmeticAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem injective_cast_arithmeticAction {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (act2 A.M.W (intMatrixCast ℚ g)) := by
  classical
  have hq : Function.Injective (intMatrixCast ℚ g).mulVec := by
    rw [Matrix.mulVec_injective_iff] at hg ⊢
    have e : (intMatrixCast ℚ g).col = fun i => algebraMap ℤ ℚ ∘ g.col i := by
      ext i k
      simp
    rw [e]
    exact linearIndependent_algebraMap_comp_iff.2 hg
  obtain ⟨s, hs⟩ := (Matrix.toLin' (intMatrixCast ℚ g)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hq)
  have h1 : LinearMap.toMatrix' s * intMatrixCast ℚ g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hs, Matrix.toLin'_one]
  have h2 (x : ι → A.M.W) : act2 A.M.W (LinearMap.toMatrix' s) (act2 A.M.W (intMatrixCast ℚ g) x) = x := by
    rw [← arithmeticAction_mul_apply, h1]
    ext i
    simp [arithmeticAction_apply, Matrix.one_apply]
  exact Function.LeftInverse.injective h2

theorem mass_intMap_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (commutant_bound_of_pow_sub g S) = FiniteRankModel.size2 S :=
        mass_map_of_injective (injective_cast_arithmeticAction hg) S

theorem binEntropy_mass_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FiniteRankModel.size2 U) :=
  Real.binEntropy_nonneg ENNReal.toReal_nonneg ((FiniteRankModel.dim_strictMono.monotone le_top).trans A.mass.le)

end MassReindexing
end ArithmeticModel
end AuxiliaryTheory
