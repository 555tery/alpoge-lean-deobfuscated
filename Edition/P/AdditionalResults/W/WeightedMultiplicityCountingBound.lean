/- Reading edition
Derives the counting inequality |Γ|T′^σ ≤ (144D)ᵐ under the stated independence,
separation, weighted order and ideal containment hypotheses.
-/

import Mathlib
import P.AdditionalResults.W.WeightedInterpolationDimensionBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.Z

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

theorem weighted_multiplicity_count_bound : NumberFieldHeights2 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli hGamma2 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have hMLeFour : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have hTranslateMem : ∀ γ ∈ Γ, ∀ b ∈ L, constrainedValue Λ u (p1 + γ) b ∈ weightedOrderIdeal (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (constrainedValue Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have hTranslateRelationZero : ∀ γ ∈ Γ, ∀ i ∈ J,
      constrainedValue Λ u (p1 + γ) (conicParam i ^ 2 - Polynomial.aeval (periodVariable i) (Λ.toPoint2 i)) = 0 :=
    fun γ hγ i hi => taylor_curve_relation_eq_zero Λ u _ i (not_mem_of_two_mul_not_mem _ _ (h2 γ hγ i hi))
  have hbase := exists_simultaneous_taylor_approx Λ hinj J u hu hli Γ p1 hGamma2 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have hSeriesStep : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have hSeriesOnL : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : ArithmeticCompatibleForms), b ∈ L →
          curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * constrainedValue Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := mul_mem_weighted_span J _ _ q b hq (mem_weighted_span_of_total_degree J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := weighted_order_ideal_mul_le (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (hTranslateMem γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have hSpanElements : ∀ hGammaNonneg16 ∈ Γ, ∀ y ∈ Ideal.span (directionalTaylorSeries Λ u (p1 + hGammaNonneg16) '' L),
          curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single hGammaNonneg16 y) := by
        intro hGammaNonneg16 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, constrainedValue Λ u (p1 + hGammaNonneg16) b = ↑(g i) := fun i => (g i).2
        choose wronskianProductTerm hFormsMem hEq33 using hg
        have hsplit : Pi.single hGammaNonneg16 y =
            ∑ i, fun γ => (Pi.single hGammaNonneg16 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              constrainedValue Λ u (p1 + γ) (wronskianProductTerm i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = hGammaNonneg16
          · subst hγ
            simp [hEq33, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact sum7 Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => hSeriesOnL _ (wronskianProductTerm i) (hFormsMem i)
      intro t
      obtain ⟨q0, hBaseQ, hBaseAux4⟩ := hbase t
      have hSpanWitnesses : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (directionalTaylorSeries Λ u (p1 + γ) '' L) ∧
          z ∈ hSupportCond m ^ ((s + 1) * T') ∧ t γ - constrainedValue Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (hBaseAux4 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z hGammaProp2 using hSpanWitnesses
      have g1 : curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => constrainedValue Λ u (p1 + γ) q0) :=
        ⟨q0, weighted_span_mono J (by omega) hBaseQ, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ hGammaNonneg16 ∈ Γ, Pi.single hGammaNonneg16 (Y hGammaNonneg16)) :=
        sum7 Λ u p1 Γ J _ (wt σ T') _ Γ _ fun hGammaNonneg16 hGammaMem => hSpanElements hGammaNonneg16 hGammaMem (Y hGammaNonneg16) (hGammaProp2 hGammaNonneg16 hGammaMem).1
      have hSuccessorBound : curve_point_gives_solution Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact constant_ideal_pow_le_weighted_order (wt σ T') hw1 _ (hGammaProp2 γ hγ).2.1⟩
      refine congr5 Λ u p1 Γ J _ (wt σ T') _ t _ (add10 Λ u p1 Γ J _ (wt σ T') _ _ _
        (add10 Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) hSuccessorBound) fun γ hγ => ?_
      have hsum : (∑ hGammaNonneg16 ∈ Γ, Pi.single hGammaNonneg16 (Y hGammaNonneg16)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (hGammaProp2 γ hγ).2.2
      linear_combination this
  have hCardMulPowersLe : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have hIndexCardLe : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (weightedBoxSide σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine card_mul_card_le_pow Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => constrainedValue Λ u (p1 + ↑x))
        ?_ ?_ (boxMultiIndex (weightedBoxSide σ T' k)) (box_multi_index_injective _) (wt σ T') ?_ ?_
      · intro x c q
        exact smul9 Λ u _ c q
      · intro x i hi
        exact hTranslateRelationZero x.1 x.2 i hi
      · exact box_multi_index_weight_lt σ T' k hMLeFour hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := hSeriesStep (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, weighted_box_card σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at hIndexCardLe
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := hIndexCardLe
  exact le_pow_of_scaled_pow_bounds _ (144 * D) (K0 + 1) m (by omega) hCardMulPowersLe
