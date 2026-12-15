/- Reading edition
Combines finite families of presentations, comparison and splitting hypotheses to obtain
uniform Mordell bounds and derives an epsilon-dependent consequence using nonnegativity.
-/

import P.Curves.P.PairHeightBoundStatements
import P.Curves.P.PresentedFamilyHeights

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open Module NumberField

theorem exists_upper_bound_fin {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem uniform_comparison_of_complete_family (all : Complete2) (cmp : Comparable2) (split : SplittingProperties2) : PsiExists2 := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : WeilFamily2) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.HasHeight2 Ψ.s Ψ.r Ψ.k (n - 1) P v → P.degree3 = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : IsFamilyHeight γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := exists_upper_bound_fin c
    obtain ⟨b', hb'⟩ := exists_upper_bound_fin c'
    refine ⟨max b b', fun F _ _ P v gen hWitness => ?_⟩
    have e := deg Ψ F P v hWitness
    have h₁ := hc _ F P _ v gen (hw F P gen e) hWitness
    have h₂ := hc' _ F P v _ gen hWitness (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := exists_upper_bound_fin c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen hWitness => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v hWitness)) (hc' F P v gen hWitness))⟩

theorem combined_bound_of_complete_family {G : ℕ → ℕ} (all : Complete2) (exists_linear_descent_of_rank_le :
    WeilOfDiscs2) (additional_joint_input_proof : DiscMordell2 G) :
    EffectiveHeightConductorBound G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => exists_linear_descent_of_rank_le γ (n - 1) (by omega) (Φ j).toPointedFamily2 _ _ _ _ _
      (Φ j).isAmple (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := exists_upper_bound_fin c
  obtain ⟨b', hb'⟩ := exists_upper_bound_fin c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (additional_joint_input_proof s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.arithmetic_term_nonneg {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.normalizedLogConductor2 := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem epsilon_bound_of_combined_bound {G : ℕ → ℕ} (H : EffectiveHeightConductorBound G) : FamilyHeightConductorBound := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.arithmetic_term_nonneg]

theorem presentation_transfer_of_comparable (cmp : Comparable2) (split : SplittingProperties2) : PsiOfOne2 := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, isAmple, -, pos, exists_decomp2, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, isAmple, pos, exists_decomp2⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, isAmple, pos, exists_decomp2⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen hWitness => ?_⟩
  have e : P.degree3 = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := hWitness
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, controlled_approx_of_same_point⟩ := all F P gen e
  have := abs_le.1 controlled_approx_of_same_point
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen hWitness hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw hWitness, le_max_left c₁ c₂]⟩

end ArithmeticCore.SmoothCurveData
