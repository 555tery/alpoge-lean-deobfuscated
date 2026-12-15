/- Reading edition
Combines polynomial and positive genus estimates into a disc bound, transfers it using a
Weil comparison, and proves monotonicity of nested bounds.
-/

import P.Curves.P.PairHeightBoundStatements
import P.Curves.F.FiniteBadLocusAndConductorBound

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module NumberField Polynomial

theorem disc_mordell_of_line_and_divisor {G G' : ℕ → ℕ} (fin : BadLocusFinite) (cmFieldPropertiesProof :
    GenusZeroMonicModels) (le : ∀ s, G' s ≤ G s)
    (lines : ∀ s : ℕ, ∀ n ≤ s, LineHeightWith2 n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (G s))
    (combinedStarData : ∀ s g n : ℕ, 0 < g → g + n ≤ s → PairHeightAt2 g n s (1 / (s + 1)) (G' s)) : DiscMordell2 G := by
  intro s F _ _ P deg sum
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have key (B : ℕ) (hB : B ≤ G s) : bound (fin F P).toFinset (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B ≤
      finrank ℚ F * ((1 + 1 / (s + 1)) * P.normalizedLogConductor2 + G s) := by
    rw [(good_outside_bad_locus_bound (fin F P) _ _).2, mul_add (finrank ℚ F : ℝ)]
    exact add_le_add le_rfl ((Nat.cast_le.2 hB).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one))
  have good := (good_outside_bad_locus_bound (fin F P) 0 0).1
  refine ⟨fun E _ _ _ u f n α hu hf => ?_, fun j I pos hj hI => ?_⟩
  · have card : n = P.degree3 := by
      rw [← (((cmFieldPropertiesProof F).1 P).2 u f hu).2, ← natDegree_map (algebraMap F E), hf, natDegree_finsetProd_X_sub_C_eq_card]
      simp
    have := (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1
      ((lines s n (by omega) F E P u f α _ deg hu hf good).trans (key _ le_rfl))
    rwa [← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E), finrank_mul_finrank] at this
  · obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ := combinedStarData s _ _ pos sum F P j I _ deg rfl rfl hj hI good
    exact ⟨E, _, ‹_›, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (key _ (le s)) (Nat.cast_nonneg _))⟩

theorem weil_bound_of_disc_mordell {G : ℕ → ℕ} (exists_linear_descent_of_rank_le : WeilOfDiscs2)
    (additional_joint_input_proof : DiscMordell2 G) : ModuliHeightConductorBound G := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, common_condition_proof, -, hk, exists_decomp2, all⟩
  obtain ⟨c', hc⟩ := exists_linear_descent_of_rank_le γ (n - 1) (by omega) Φ ν ν' s r k common_condition_proof hk exists_decomp2
  refine ⟨c + c', fun d F _ _ deg le P gen card => ?_⟩
  obtain ⟨w, hw, controlled_approx_of_same_point⟩ := all F P gen card
  linarith [(abs_le.1 controlled_approx_of_same_point).2, hc F P w gen hw _ (additional_joint_input_proof d F P deg (by omega))]

theorem le_jump {G : ℕ → ℕ} (h : ∀ b, b < G b) (b : ℕ) : G b ≤ V.Vojta.jump2 G b := by
  have le (n b : ℕ) : b ≤ G^[n] b := Function.id_le_iterate_of_id_le (fun b => (h b).le) n b
  have pos : 0 < G^[99] b := ((Nat.zero_le b).trans_lt (h b)).trans_le (le 98 (G b))
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 pos
  rw [V.Vojta.jump2, hn]
  exact le n (G b)

theorem nested_bound_le_succ (n b : ℕ) : nestedBound2 n b ≤ nestedBound2 (n + 1) b := by
  have succ (n : ℕ) : nestedBound2 (n + 1) = V.Vojta.jump2 (nestedBound2 n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : ∀ b, b < nestedBound2 n b := by
    induction n with
    | zero => exact fun b => (Nat.le_add_right b 5).trans_lt (lt_ack_right _ _)
    | succ n ih => exact fun b => succ n ▸ (ih b).trans_le (le_jump ih b)
  exact succ n ▸ le_jump (lt n) b

end ArithmeticCore.SmoothCurveData
