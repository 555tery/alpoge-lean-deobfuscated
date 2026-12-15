/- Reading edition
Characterizes containment of graded subspace images by vanishing matrix blocks and proves
that unitriangular endomorphisms preserve upper tails and are closed under multiplication.
-/

module

public import P.PrimeCoordinates.I.IntegerGradingsAndOppositeFiltrations

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem endo_range_smul_le (c : K) (f : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (c • f) ≤ endoRange f :=
    Sub.endoMap_smul_le c f ⊤

theorem endo_range_zero : endoRange (0 : M.toSubmoduleModel.endomorphismAlgebra) = ⊥ := Sub.mapEnd_zero ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toSubmoduleModel.endomorphismAlgebra) : Stab f ⊤ := le_top

theorem map_const_bot (f : M.toSubmoduleModel.endomorphismAlgebra) : Stab f ⊥ := (Sub.endoMap_bot f).le

theorem endo_map_eq_of_unit {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (h : Stab u.1 S) : S.mapEnd u.1 = S :=
  FiniteRankModel.eq_of_le_of_dim_le h (dim_endoMap_unit u S).ge

theorem inv2 {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.endo_map_eq_of_unit]
  rw [← Sub.mapEnd_mul, Units.inv_mul, Sub.mapEnd_one]
end Stab

def stabilizerAlgebra (S : M.Sub Unit) : Subalgebra K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one2 S).smul c

namespace IntegerGrading
variable (G : IntegerGrading M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_proj_mul fun a => G.ext_mul_proj (h a)

theorem block_diagonal_mul (φ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.subst_computed_inputs φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.proj_mul_diagonal, smul_mul_assoc, smul_mul_assoc]

theorem block_mul_diagonal (φ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (f * G.subst_computed_inputs φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.diagonal_mul_proj, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem mul_eq_sum_proj_mul (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.subst_computed_inputs χ := G.ext_mul_proj fun m => by rw [mul_assoc, G.diagonal_mul_proj, mul_smul_comm, hχ]
  have h₂ : G.subst_computed_inputs χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.ext_proj_mul fun k => by
    simp only [← mul_assoc, G.proj_mul_diagonal, Finset.mul_sum, mul_smul_comm, G.proj_mul_proj, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.subst_computed_inputs χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem mul_proj_eq_of_block_support {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.ext_blocks fun a c => ?_
  rw [mul_assoc, mul_assoc, G.proj_mul_proj, ← mul_assoc (G.π a) (G.π (σ b)), G.proj_mul_proj]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def leadingCoefficientSpace (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, endoRange (G.π l)

theorem upper_tail_eq_graded_span (i : ℤ) : G.upperTail i = G.leadingCoefficientSpace (Set.Ici i) := rfl

theorem lower_tail_eq_graded_span (i : ℤ) : G.lowerTail i = G.leadingCoefficientSpace (Set.Iio i) := rfl

theorem endo_map_graded_span (f : M.toSubmoduleModel.endomorphismAlgebra) (s : Set ℤ) :
    (G.leadingCoefficientSpace s).mapEnd f = ⨆ l ∈ s, endoRange (f * G.π l) := by
  simp only [leadingCoefficientSpace, FiniteRankModel.endoMap_iSup, endoRange_mul]

theorem proj_range_le_graded_span {s : Set ℤ} {l : ℤ} (h : l ∈ s) : endoRange (G.π l) ≤ G.leadingCoefficientSpace s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => endoRange (G.π l)) l h

theorem range_le_graded_span_iff {s : Set ℤ} : endoRange f ≤ G.leadingCoefficientSpace s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have hPiIndicatorMul : ∀ a, G.π a * (G.prob s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, prob, G.proj_mul_diagonal, smul_mul_assoc]
  rw [leadingCoefficientSpace, ← G.endoRange_setProj, endoRange_le_iff_mul_eq (G.setProj_idempotent s)]
  refine ⟨fun h a ha => ?_, fun h => G.ext_proj_mul fun a => ?_⟩
  · rw [← h, hPiIndicatorMul, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [hPiIndicatorMul, ha, h a]

theorem map_graded_span_le_iff {s t : Set ℤ} :
    (G.leadingCoefficientSpace s).mapEnd f ≤ G.leadingCoefficientSpace t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.endo_map_graded_span, iSup_le_iff, G.range_le_graded_span_iff, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem map_upper_tail_le_iff {i j : ℤ} :
    (G.upperTail i).mapEnd f ≤ G.upperTail j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [upper_tail_eq_graded_span, map_graded_span_le_iff, Set.mem_Ici, not_le, ge_iff_le]

theorem map_lower_tail_le_iff {i j : ℤ} :
    (G.lowerTail i).mapEnd f ≤ G.lowerTail j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [lower_tail_eq_graded_span, map_graded_span_le_iff, Set.mem_Iio, not_lt, ge_iff_le]

theorem diagonal_stab_graded_span (φ : ℤ → K) (s : Set ℤ) : Stab (G.subst_computed_inputs φ) (G.leadingCoefficientSpace s) :=
  G.map_graded_span_le_iff.2 fun a ha b hb => by
    rw [G.proj_mul_diagonal, smul_mul_assoc, G.trace_zero_on_real_span a b (by rintro rfl; exact ha hb), smul_zero]

def IsLowerUnitriangular (g : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem unitriangular_iff_raises_tail : G.IsLowerUnitriangular g ↔ ∀ i, (G.upperTail i).mapEnd (g - 1) ≤ G.upperTail (i + 1) := by
  simp only [map_upper_tail_le_iff, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem IsLowerUnitriangular.diagonal_equalizer_stable (h : G.IsLowerUnitriangular g) (i : ℤ) : Stab g (G.upperTail i) :=
  G.map_upper_tail_le_iff.2 fun a ha b hb => by rw [h a b (by omega), G.trace_zero_on_real_span a b (by omega)]

theorem IsLowerUnitriangular.mul (hf : G.IsLowerUnitriangular f) (hg : G.IsLowerUnitriangular g) : G.IsLowerUnitriangular (f * g) := by
  refine unitriangular_iff_raises_tail.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ (unitriangular_iff_raises_tail.1 hg i))
  rw [Sub.mapEnd_mul]
  exact (Sub.map_end_mono _ (hg.diagonal_equalizer_stable i)).trans (unitriangular_iff_raises_tail.1 hf i)

theorem IsLowerUnitriangular.eq_one_of_stabilizes_grading (h : G.IsLowerUnitriangular g) (h' : ∀ i, Stab g (G.lowerTail i)) : g = 1 := by
  refine G.ext_blocks fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.map_lower_tail_le_iff.1 (h' a) a le_rfl b hab, G.trace_zero_on_real_span a b hab.ne']
end IntegerGrading
end AuxiliaryTheory.PrimeCoordinates
