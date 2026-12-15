/- Reading edition
Combines the tower Witt polynomial reduction, finiteness of bounded tower data, and
auxiliary estimates to derive the frame height criterion for the unrestricted set.
-/

module
public import P.Vojta.A.AuxiliaryTowerCriterionAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height
open ArithmeticCore.UniformSelection.Core (ImportedModel)

theorem frame_height_criterion_reduction : frameHeightCriterionReduction := by
  intro hRatCase hModelEstimate2 hSupport26 hTransfer36 γ Φ B _ _ _ s 𝓜 I hs htSpec7 hModelData3 δ hδ C
  obtain ⟨D, c₀, hDAux2⟩ := hRatCase γ Φ B s 𝓜 hs
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ :=
    ⟨⌈(((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2) / δ⌉₊, by rw [← div_le_iff₀ hδ]; exact Nat.le_ceil _⟩
  obtain ⟨n, W, k, hn, hCSpec12⟩ := hDAux2 l
  obtain ⟨e, he⟩ := hModelEstimate2 γ Φ B s 𝓜 I htSpec7 hModelData3 n k hn C
  refine ⟨e, fun d _ r hr => ?_⟩
  obtain ⟨ρ', hRhoBound2, hRhoPrimeSpec2⟩ := he {κ | κ.Admissible3 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d
    (2 * Fintype.card Φ * d * max C 0 + 1) (hSupport26 Φ B s l c₀ W (W * d + 1)) (hCSpec12 (W * d + 1) I htSpec7) r hr
  have hAPos : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), lt_min hRhoBound2 (by positivity), ?_⟩
  intro F _ _ hd J c t ϑ v hDiscr3 hSetup13 hc hComparisonStep hWitness hDEstimate2 hW hELocal a b hSumAux
  have hUnitAux3 : IsUnit (evaluationHom2 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDEstimate2
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (htSpec7 F c t ϑ v hSetup13 hUnitAux3 hW hELocal).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', hOrderBound3⟩ :=
    hTransfer36 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at hOrderBound3
  have hBasicBound : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min hRhoBound2 (by positivity)
  have hMassAux : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hAPos]; exact_mod_cast Nat.succ_pos _
  have hCardSmall : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hIndexJ : 1 ≤ J := by
    by_contra h
    have h := not_le.mp h
    nlinarith [mul_pos hm0 (sub_pos.2 h)]
  have hOneLeH : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hWitness f
    simp only [StatementData.ht, hd] at h
    have hdNonneg : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hdNonneg] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hdNonneg.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J := Finset.sum_le_sum fun f _ => hOneLeH f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hXZero : (0 : ℝ) ≤ Fintype.card Φ * d * max C 0 * J := by
    have := le_max_right C 0; positivity
  have hqPos2 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hqLower : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hAPos]; push_cast; linarith
  have hT1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_right hH hqPos2]
  have hUpperBound : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hDense : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left hDiscr3 hDense
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right hMassAux (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hDense, mul_le_mul_of_nonneg_right hqLower (by linarith : (0 : ℝ) ≤ J)]
  have hDisjoint : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hSumAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl hDisjoint
  have hSBound := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine hRhoPrimeSpec2 F hd J c t ϑ v u a' b' (hDiscr3.trans ?_) hSetup13 (fun g =>
      (hc g).trans ?_) hComparisonStep hWitness ?_ hDEstimate2 hW hELocal
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) = (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at hOrderBound3
    have hJLe10 : J ≤ d * J := by nlinarith
    linarith

end ArithmeticCore.V.AuxiliaryTower
