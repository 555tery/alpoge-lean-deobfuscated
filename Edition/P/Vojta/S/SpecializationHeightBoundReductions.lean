/- Reading edition
Combines counting and logarithmic form hypotheses to obtain two height reductions,
handling zero families and enlarging errors using discriminant nonnegativity.
-/

module

public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData NumberField Height Real Module

theorem log_abs_discr_nonneg50 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem specialization_height_bound_mono_error {P : Pair} {m k N : ℕ} {f : Fin N → P.K} {U : P.SpecializationModel f} {d : ℕ} {ε : ℝ}
    {err err' : ℝ → ℝ} (h : P.SpecializationHeightBound m k U d ε err) (hle : ∀ L, 0 ≤ L → err L ≤ err' L) :
    P.SpecializationHeightBound m k U d ε err' := by
  intro F _ _ hd φ
  linarith [h F hd φ, hle _ (log_abs_discr_nonneg50 F)]

def zeroSpecializationModel (P : Pair) (N : ℕ) : P.SpecializationModel (0 : Fin N → P.K) where
  A := Algebra.adjoin ℚ (Set.range P.x)
  fg := by classical exact ⟨Finset.univ.image P.x, by simp⟩
  mapped_mem_singleton_field i := Algebra.subset_adjoin ⟨i, rfl⟩
  adjoinMem _ := Subalgebra.zero_mem _

theorem zero_specialization_height_bound (count : TruncatedCountProperties) (P : Pair) (m k N d : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {err : ℝ → ℝ} (hErrNonneg12 : ∀ L, 0 ≤ L → 0 ≤ err L) : P.SpecializationHeightBound m k (zeroSpecializationModel P N) d ε err := by
  intro F _ _ hd φ
  have hf : (fun i : Fin N => φ ⟨(0 : Fin N → P.K) i, (zeroSpecializationModel P N).adjoinMem i⟩) = 0 := by
    funext i
    exact (congrArg φ (Subtype.ext rfl)).trans (map_zero φ)
  rw [hf, logHeight_zero, zero_div]
  have h1 := (count P F fun i => φ ⟨P.x i, (zeroSpecializationModel P N).mapped_mem_singleton_field i⟩).2.1
  have h2 : 0 ≤ logHeight (fun i => φ ⟨P.x i, (zeroSpecializationModel P N).mapped_mem_singleton_field i⟩) :=
    Real.log_nonneg (one_le_mulHeight _)
  have h3 := hErrNonneg12 _ (log_abs_discr_nonneg50 F)
  have h4 := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) h1
  have h5 := mul_nonneg (add_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hε)
    (div_nonneg h2 (Nat.cast_nonneg d : (0 : ℝ) ≤ d))
  linarith

theorem scaled_error_le_abs_linear_bound (m d : ℕ) (C C' L : ℝ) (hL : 0 ≤ L) :
    (m : ℝ) * (C * (1 + L) / d) + C' ≤ (m * |C| + |C'|) * (1 + L) := by
  have h1 : 0 ≤ 1 + L := by linarith
  have h2 : C * (1 + L) / d ≤ |C| * (1 + L) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.cast_zero, div_zero]
      exact mul_nonneg (abs_nonneg C) h1
    · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [div_le_iff₀ (by linarith)]
      calc C * (1 + L) ≤ |C| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self C) h1
        _ ≤ |C| * (1 + L) * d := le_mul_of_one_le_right (mul_nonneg (abs_nonneg C) h1) hd'
  have h3 : C' ≤ |C'| * (1 + L) :=
    (le_abs_self C').trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  calc (m : ℝ) * (C * (1 + L) / d) + C' ≤ m * (|C| * (1 + L)) + |C'| * (1 + L) := add_le_add h4 h3
    _ = (m * |C| + |C'|) * (1 + L) := by ring

theorem height_steps_of_count_and_forms : HeightConsequencesFromSpecialization := by
  intro count forms2
  refine ⟨fun 𝒟 frames P m k N f hf ε hε => ?_, fun frames P m k N f hf d ε hε => ?_⟩
  · by_cases hNonzero41 : f = 0
    · subst hNonzero41
      exact ⟨zeroSpecializationModel P N, fun d _ => ⟨0, zero_specialization_height_bound count P m k N d hε.le fun L _ => by simp⟩⟩
    · obtain ⟨U, hU⟩ := forms2 𝒟 _ frames P m k N f hf hNonzero41 ε hε
      refine ⟨U, fun d hd => ?_⟩
      obtain ⟨C, C', h⟩ := hU d hd
      exact ⟨m * |C| + |C'|, specialization_height_bound_mono_error h fun L hL => scaled_error_le_abs_linear_bound m d C C' L hL⟩
  · by_cases hNonzero41 : f = 0
    · subst hNonzero41
      refine ⟨zeroSpecializationModel P N, 0, zero_specialization_height_bound count P m k N d hε.le fun L hL => ?_⟩
      show 0 ≤ (m : ℝ) * (L / d) + 0
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hL (Nat.cast_nonneg d))) le_rfl
    · obtain ⟨U, hU⟩ := forms2 {d} _ (frames d) P m k N f hf hNonzero41 ε hε
      obtain ⟨C, C', h⟩ := hU d (Set.mem_singleton d)
      refine ⟨U, m * (C / d) + C', specialization_height_bound_mono_error h fun L _ => le_of_eq ?_⟩
      show (m : ℝ) * ((L + C) / d) + C' = m * (L / d) + (m * (C / d) + C')
      ring

end ArithmeticCore.V.importedCharts
