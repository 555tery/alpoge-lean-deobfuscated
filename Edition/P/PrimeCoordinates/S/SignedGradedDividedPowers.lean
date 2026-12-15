/- Reading edition
Defines signed graded additive families, derives their diagonal scaling law, and uses
coefficient uniqueness over infinite fields to prove the divided power multiplication
formula.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.PrimeCoordinates.G.GradedBlocksAndTailStabilizers

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem coeff_eq_zero_of_sum_smul_eq_zero [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure SignedGradedFamily (G : IntegerGrading M) (ε : ℤ) (U : ℕ → M.toSubmoduleModel.endomorphismAlgebra) (u : K →
    M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  matrixBlock : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem GradedSL2Data.upper_signed_family (S : GradedSL2Data M) : SignedGradedFamily S.toIntegerGrading 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.proj_mul_U]
  matrixBlock α i l := by rw [one_mul, S.proj_u_proj_add]
  off α i j h := S.proj_u_proj_zero_of_gt α i j (by omega)
  add := S.u_add

theorem GradedSL2Data.lower_signed_family (S : GradedSL2Data M) : SignedGradedFamily S.toIntegerGrading (-1) S.V S.v where
  sign := .inr rfl
  zero := S.V_zero
  deg i l := by simpa using S.proj_add_mul_V (i + -1 * l) l
  matrixBlock α i l := by simpa using S.proj_add_v_proj α (i + -1 * l) l
  off α i j h := S.proj_v_proj_zero_of_lt α i j (by omega)
  add := S.v_add

namespace SignedGradedFamily
variable {G : IntegerGrading M} {ε : ℤ} {U : ℕ → M.toSubmoduleModel.endomorphismAlgebra} {u : K →
    M.toSubmoduleModel.endomorphismAlgebra} (h : SignedGradedFamily G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | hNegOne2
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hNegOne2]
    rcases h.sign with rfl | rfl <;> ring

theorem diagonal2 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.matrixBlock α i 0

theorem eval_zero_eq_one : u 0 = 1 := by
  refine G.ext_blocks fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.trace_zero_on_real_span i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.diagonal2, G.idem]
    · rw [h.matrixBlock, zero_pow l.succ_ne_zero, zero_smul, G.trace_zero_on_real_span]
      rcases h.sign with rfl | rfl <;> omega

def scaleParameter (α : K) : M.toSubmoduleModel.endomorphismAlgebraˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.eval_zero_eq_one]
  inv_val := by rw [← h.add, neg_add_cancel, h.eval_zero_eq_one]

theorem scale_parameter_add (α β : K) : h.scaleParameter (α + β) = h.scaleParameter α * h.scaleParameter β := Units.ext (h.add α β)

theorem scale_parameter_zero : h.scaleParameter 0 = 1 := Units.ext h.eval_zero_eq_one

theorem scale_parameter_neg (α : K) : h.scaleParameter (-α) = (h.scaleParameter α)⁻¹ := Units.ext rfl

theorem diagonal_mul_scaled_eval {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.subst_computed_inputs τ * u (α * t) = u α * G.subst_computed_inputs τ := by
  refine G.ext_blocks fun i j => ?_
  rw [G.block_diagonal_mul, G.block_mul_diagonal]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.matrixBlock, h.matrixBlock, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem diagonal_equalizer_stable {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.stab_of_stab_blocks_and_proj (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.topPath T
  · rw [h.matrixBlock]
    exact ((hU l).mul (hπ _)).smul _

theorem block_mul_eval_eq_sum (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mul_eq_sum_proj_mul ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.matrixBlock, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.matrixBlock, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.ext_mul_proj fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := coeff_eq_zero_of_sum_smul_eq_zero (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.block_mul_eval_eq_sum α 1 i (l + m)
    rw [← h.add, h.matrixBlock, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem proj_span_eval_one_eq_coeff_span (s : Set ℤ) :
    ⨆ i, ((G.leadingCoefficientSpace s).mapEnd (u 1)).mapEnd (G.π i) = ⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l) := by
  simp only [← Sub.mapEnd_mul]
  simp only [G.endo_map_graded_span]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, endo_range_zero]
      exact bot_le
    · rw [h.matrixBlock]
      exact (endo_range_smul_le _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => endoRange (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.matrixBlock, one_pow, one_smul]

theorem coeff_span_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, endoRange (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, endoRange (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => endoRange (U m * G.π l)) m)
  simp only [Stab, FiniteRankModel.endoMap_iSup, ← endoRange_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.proj_mul_proj]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, endo_range_zero]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (endo_range_smul_le _ _).trans (le l hl _)
end SignedGradedFamily
end AuxiliaryTheory.PrimeCoordinates
