/- Reading edition
Develops tensor dimension estimates using matrix images and kernels, then proves dimension
multiplicativity for images of kernel intersections under suitable multiplicativity
hypotheses.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxioms
public import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorDimension
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubmoduleModel.{u} R}

theorem mem_tensor_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_pi2 (mem_comap2.trans ?_)
  rw [arithmeticAction_of_selection_entries Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_pi2

theorem tensor_eq_comap_prod_comm (S : M.Sub ι) (T : M.Sub κ) : T.vectorTimesRow S =
    (S.vectorTimesRow T).comap2 (selectionMatrix R (Equiv.prodComm ι κ)) :=
  ext2 fun _ => mem_tensor_iff.trans <| and_comm.trans <| Iff.symm <| mem_comap_reindex.trans mem_tensor_iff

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).vectorTimesRow T = ⊥ :=
  bot_unique fun _ hx => mem_bot2.2 <| funext fun p => congrFun (mem_bot2.1 ((mem_tensor_iff.1 hx).1 p.2)) p.1

open Classical in
def kroneckerOne (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem action_kronecker_one_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    act2 M.W (kroneckerOne κ t) x p = act2 M.W t (fun i => x (i, p.2)) p.1 := by
  rw [arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [kroneckerOne, hk.symm]) (by simp)]
  simp [kroneckerOne]

theorem map_kronecker_one_comp (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (kroneckerOne κ t)).map (kroneckerOne κ s) = X.map (kroneckerOne κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      act2 M.W (kroneckerOne κ s) (act2 M.W (kroneckerOne κ t) x) = act2 M.W (kroneckerOne κ (s * t)) x := fun x => by
    funext p
    simp only [action_kronecker_one_apply, arithmeticAction_mul_apply]
  refine ext2 fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem map_kronecker_one_tensor_le (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.vectorTimesRow T).map (kroneckerOne κ t) ≤ (S.map t).vectorTimesRow T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := mem_tensor_iff.1 hx
  simp only [mem_tensor_iff, action_kronecker_one_apply]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => act2 M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [arithmeticAction_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem tensor_inf_comap_kronecker_one_bot (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.vectorTimesRow T ⊓ comap2 (kroneckerOne κ t) ⊥ = (S ⊓ comap2 t ⊥).vectorTimesRow T :=
  ext2 fun x => by
    simp only [mem_inf2, mem_tensor_iff, mem_comap2, mem_bot2, funext_iff, action_kronecker_one_apply, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem map_from_rows_inf_ker_fst [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap2 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap2 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, comap_comap2, map_map2]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have hActionEqZeroRows : ∀ x ∈ (n ⊓ comap2 k ⊥).1,
      act2 M.W (Matrix.fromRows k p) x = act2 M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [arithmeticAction_fromRows, arithmeticAction_fromRows, arithmeticAction_zero_apply, mem_bot2.1 (mem_comap2.1 hx.2)]
  exact ext2 fun y => exists_congr fun x => and_congr_right fun hx => by rw [hActionEqZeroRows x hx]

theorem inf_ker_inf_ker_eq_inf_ker_from_rows (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap2 k ⊥ ⊓ comap2 p ⊥ = n ⊓ comap2 (Matrix.fromRows k p) ⊥ :=
  ext2 fun x => by
    simp only [mem_inf2, mem_comap2, mem_bot2, arithmeticAction_fromRows, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem ker_from_rows_zero_one [DecidableEq ι'] :
    comap2 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => mem_bot2.2 <| funext fun i => by
    simpa [arithmeticAction_fromRows] using congrFun (mem_bot2.1 (mem_comap2.1 hx)) (.inr i)

end Elements

section DimensionTheory2
variable {M : FiniteRankModel.{u} R}

theorem dim_tensor_comm (S : M.Sub ι) (T : M.Sub κ) : size2 (M := M) (T.vectorTimesRow S) = size2 (M := M) (S.vectorTimesRow T) := by
  rw [tensor_eq_comap_prod_comm, dim_comap_selection_matrix]

def TensorDimMultiplicative (T : M.Sub κ) (S : M.Sub ι) : Prop := size2 (M := M) (S.vectorTimesRow T) = size2 S * size2 T

theorem dim_tensor_eq_map_add_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    size2 (M := M) (S.vectorTimesRow T) =
      size2 (M := M) ((S.vectorTimesRow T).map (kroneckerOne κ t)) + size2 (M := M) ((S ⊓ comap2 t ⊥).vectorTimesRow T) := by
  rw [← tensor_inf_comap_kronecker_one_bot, ← dim_eq_map_add_ker]

theorem dim_tensor_le_map_add_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    size2 (M := M) (S.vectorTimesRow T) ≤ size2 (M := M) ((S.map t).vectorTimesRow T) + size2 (M :=
        M) ((S ⊓ comap2 t ⊥).vectorTimesRow T) := by
  rw [dim_tensor_eq_map_add_kernel t]
  exact add_le_add_left (dim_strictMono.monotone (map_kronecker_one_tensor_le t S T)) _

variable {T : M.Sub κ}

theorem dim_map_tensor_of_multiplicative (t : Matrix ι' ι R) {S : M.Sub ι} (hS : TensorDimMultiplicative T S)
    (hK : TensorDimMultiplicative T (S ⊓ comap2 t ⊥)) :
    size2 (M := M) ((S.vectorTimesRow T).map (kroneckerOne κ t)) = size2 (M := M) (S.map t) * size2 T := by
  have e := dim_tensor_eq_map_add_kernel t S T
  rw [hS, hK, dim_eq_map_add_ker t S] at e
  linarith

theorem dim_tensor_map_of_multiplicative (t : Matrix ι' ι R) {S : M.Sub ι} (hS : TensorDimMultiplicative T S)
    (hK : TensorDimMultiplicative T (S ⊓ comap2 t ⊥)) :
    size2 (M := M) (S.map t) * size2 T ≤ size2 (M := M) ((S.map t).vectorTimesRow T) :=
  (dim_map_tensor_of_multiplicative t hS hK).ge.trans (dim_strictMono.monotone (map_kronecker_one_tensor_le t S T))

theorem dim_tensor_kernel_of_composite (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : TensorDimMultiplicative T n)
    (hK : TensorDimMultiplicative T (n ⊓ comap2 (π * q) ⊥)) (hq : TensorDimMultiplicative T (n.map q)) :
    size2 (M := M) ((n.map q ⊓ comap2 π ⊥).vectorTimesRow T) ≤ size2 (M := M) (n.map q ⊓ comap2 π ⊥) * size2 T := by
  have image : size2 (M := M) (n.map (π * q)) * size2 T ≤ size2 (M := M) (((n.map q).vectorTimesRow T).map (kroneckerOne κ π)) := by
    rw [← dim_map_tensor_of_multiplicative _ hn hK, ← map_kronecker_one_comp]
    exact dim_strictMono.monotone (SubmoduleModel.Sub.map_mono2 _ (map_kronecker_one_tensor_le q n T))
  have e := dim_tensor_eq_map_add_kernel π (n.map q) T
  rw [hq, dim_eq_map_add_ker π (n.map q), SubmoduleModel.Sub.map_map2] at e
  linarith

theorem multiplicative_map_inf_kernel {n : M.Sub ι}
    (maps2 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), TensorDimMultiplicative T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), TensorDimMultiplicative T (n ⊓ comap2 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : TensorDimMultiplicative T ((n ⊓ comap2 k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (dim_tensor_map_of_multiplicative p (kernels k) (by rw [inf_ker_inf_ker_eq_inf_ker_from_rows]; exact kernels _))
  have hn : TensorDimMultiplicative T n := by simpa using maps2 (1 : Matrix ι ι R)
  have upper := dim_tensor_kernel_of_composite (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (maps2 _)
  rw [map_from_rows_inf_ker_fst, dim_map_of_comap_bot ker_from_rows_zero_one] at upper
  have lower := dim_tensor_le_map_add_kernel (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ comap2 k ⊥).map p) T
  rw [ker_from_rows_zero_one, inf_bot_eq, bot_tensor, dim_bot, add_zero] at lower
  exact lower.trans upper

end DimensionTheory2

end AuxiliaryTheory.PlanarValuation.TensorDimension
