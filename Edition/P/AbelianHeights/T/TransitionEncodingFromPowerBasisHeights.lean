/- Reading edition
Converts rational power basis coefficient estimates into a transition encoding with
bounded integer entries by clearing denominators and controlling numerator heights.
-/

module
public import P.AbelianHeights.S.ScaledConeChartArithmeticConditions
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module AtlasAssembly

private lemma log_den_and_num_le_logHeight (q : ℚ) :
    Real.log q.den ≤ logHeight ![(1 : ℚ), q] ∧
      Real.log (max 1 |(q.num : ℝ)|) ≤ logHeight ![(1 : ℚ), q] := by
  have h : logHeight ![(1 : ℚ), q] = Real.log (max (q.num.natAbs : ℝ) q.den) := by
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [h]
  constructor
  · exact Real.log_le_log (by linarith) (le_max_right _ _)
  · have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hmax : max 1 |(q.num : ℝ)| ≤ max (q.num.natAbs : ℝ) q.den := by
      rw [habs]
      exact max_le (hden.trans (le_max_right _ _)) (le_max_left _ _)
    exact Real.log_le_log (by positivity) hmax

private lemma integer_log_height_mul_le6 (a b : ℤ) : ArithmeticCore.integerLogHeight (a * b) ≤ ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [abs_mul]
  refine max_le ?_ ?_
  · nlinarith [le_max_left (1 : ℝ) |(a : ℝ)|, le_max_left (1 : ℝ) |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private lemma exists_common_denominator_height_bounds {ι : Type} [Fintype ι] (c : ι → ℚ) (B : ℝ)
    (hc : ∀ i, logHeight ![(1 : ℚ), c i] ≤ B) :
    ∃ (n : ℤ) (N : ι → ℤ), 0 < n ∧ (∀ i, c i = (N i : ℚ) / n) ∧
      ArithmeticCore.integerLogHeight n ≤ Fintype.card ι * B ∧ ∀ i, ArithmeticCore.integerLogHeight (N i) ≤ (Fintype.card ι + 1) * B := by
  set n : ℤ := ∏ i, ((c i).den : ℤ) with hnDef
  have hn : 0 < n := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
  have hdvd : ∀ i, ((c i).den : ℤ) ∣ n := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hNLe : ArithmeticCore.integerLogHeight n ≤ Fintype.card ι * B := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold ArithmeticCore.integerLogHeight
    rw [abs_of_pos (by exact_mod_cast hn), max_eq_right hn1, hnDef]
    push_cast
    rw [Real.log_prod (fun i _ => by have := (c i).den_pos; positivity)]
    calc ∑ i, Real.log ((c i).den : ℝ) ≤ ∑ _i : ι, B :=
          Finset.sum_le_sum fun i _ => (log_den_and_num_le_logHeight (c i)).1.trans (hc i)
      _ = Fintype.card ι * B := by simp
  refine ⟨n, fun i => (c i).num * (n / (c i).den), hn, fun i => ?_, hNLe, fun i => ?_⟩
  · have hDenNe : (((c i).den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (c i).den_nz
    have hNNe : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Int.cast_mul, Int.cast_div (hdvd i) hDenNe]
    conv_lhs => rw [← Rat.num_div_den (c i)]
    field_simp
    push_cast
    ring
  · have hq : 0 < (n / (c i).den : ℤ) :=
      Int.ediv_pos_of_pos_of_dvd hn (by exact_mod_cast (c i).den_pos.le) (hdvd i)
    have hle : ArithmeticCore.integerLogHeight (n / (c i).den) ≤ ArithmeticCore.integerLogHeight n := by
      unfold ArithmeticCore.integerLogHeight
      refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
      rw [abs_of_pos (by exact_mod_cast hq), abs_of_pos (by exact_mod_cast hn)]
      exact_mod_cast Int.ediv_le_self _ hn.le
    calc ArithmeticCore.integerLogHeight ((c i).num * (n / (c i).den))
        ≤ ArithmeticCore.integerLogHeight (c i).num + ArithmeticCore.integerLogHeight (n / (c i).den) := integer_log_height_mul_le6 _ _
      _ ≤ B + Fintype.card ι * B :=
          add_le_add ((log_den_and_num_le_logHeight (c i)).2.trans (hc i)) (hle.trans hNLe)
      _ = (Fintype.card ι + 1) * B := by ring

private lemma power_basis_expansion_of_rat_coeffs {K : Type} [Field K] [CharZero K] {m : ℕ} {θ α : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hc : ∀ k, c k = (N k : ℚ) / n) : hasPowerBasisExpansion θ n N α := by
  unfold hasPowerBasisExpansion
  rw [hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k]
  push_cast
  rfl

private def encodePowerBasisCoefficients {𝒞 : Cone} {d₀ d' : ℕ} (n : ℤ)
    (N : Fin d' ⊕ Fin d' ⊕ Fin d₀ → ℤ) : AtlasAssembly 𝒞 d₀ d' → ℤ
  | Sum.inr (Sum.inl (Sum.inl _)) => n
  | Sum.inr (Sum.inl (Sum.inr i)) => N i
  | _ => 0

private lemma finrank_rat_le_of_extension (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] : finrank ℚ L ≤ finrank ℚ L' :=
  LinearMap.finrank_le_finrank_of_injective (f := (algebraMap L L').toRatAlgHom.toLinearMap)
    (algebraMap L L').injective

private lemma logHeight_le_of_normalized_bound {F : Type} [Field F] [NumberField F] {d : ℕ} {C₀ J : ℝ}
    (hIndexJ : 0 ≤ J) (hF : finrank ℚ F ≤ d) (x : F)
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ C₀ * (J + 1)) :
    logHeight ![(1 : F), x] ≤ d * max C₀ 0 * (J + 1) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at hx
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (0 : ℝ) ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  have hd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  calc logHeight ![(1 : F), x] ≤ C₀ * (J + 1) * finrank ℚ F := hx
    _ ≤ max C₀ 0 * (J + 1) * finrank ℚ F := mul_le_mul_of_nonneg_right h1 hpos.le
    _ ≤ max C₀ 0 * (J + 1) * d := mul_le_mul_of_nonneg_left hd h2
    _ = d * max C₀ 0 * (J + 1) := by ring

private lemma exists_bounded_power_basis_coeffs {d : ℕ} {C₀ C₁ J : ℝ} (hIndexJ : 0 ≤ J)
    (hC₁ : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
      ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
        (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
          C₁ * (logHeight ![(1 : L), θ] + 1)) ∧
        ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, logHeight ![(1 : ℚ), c k] ≤
            C₁ * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1))
    {F : Type} [Field F] [NumberField F] (hF : finrank ℚ F ≤ d) (θ α : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hThetaHeight3 : logHeight ![(1 : F), θ] / finrank ℚ F ≤ C₀ * (J + 1))
    (hAlphaHeight2 : logHeight ![(1 : F), α] / finrank ℚ F ≤ C₀ * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by
  obtain ⟨c, hc, hk⟩ := (hC₁ F hF θ hθ).2 α
  refine ⟨c, hc, fun k => (hk k).trans ?_⟩
  have e1 := logHeight_le_of_normalized_bound hIndexJ hF θ hThetaHeight3
  have e2 := logHeight_le_of_normalized_bound hIndexJ hF α hAlphaHeight2
  have n1 := logHeight_nonneg ![(1 : F), θ]
  have hHeightNonneg := logHeight_nonneg ![(1 : F), α]
  have hM : (0 : ℝ) ≤ d * max C₀ 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hX : logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 ≤
      (2 * d * max C₀ 0 + 1) * (J + 1) := by nlinarith
  calc C₁ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1)
      ≤ max C₁ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max C₁ 0 * ((2 * d * max C₀ 0 + 1) * (J + 1)) :=
        mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ = max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by ring

theorem transition_encoding_of_height_bounds : TransitionEncodingFromHeights := by
  intro hCAux4 𝒞 g d K C₀ a₀ α
  obtain ⟨C₁, hC₁⟩ := hCAux4 d
  refine ⟨(3 * d + 1) * (max C₁ 0 * (2 * d * max C₀ 0 + 1)), ?_⟩
  intro L L' _ _ _ _ _ t y D replicatedSquareIndex hGood hD hDLe2 h1 h2 h3 h4
  have hIndexJ : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hRankAux2 : finrank ℚ L' ≤ d := hGood.1
  have hDegreeBound : finrank ℚ L ≤ d := (finrank_rat_le_of_extension L L').trans hRankAux2
  set B := max C₁ 0 * (2 * d * max C₀ 0 + 1) * (normalizedLogHeight3 t + 1) with hBDef4
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ d * max C₀ 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
  obtain ⟨c₁, hc₁, hk₁⟩ := exists_bounded_power_basis_coeffs hIndexJ hC₁ hRankAux2 D.scalar5 replicatedSquareIndex.scalar5 hD.1 h1 h2
  obtain ⟨c₂, hc₂, hk₂⟩ := exists_bounded_power_basis_coeffs hIndexJ hC₁ hRankAux2 replicatedSquareIndex.scalar5 D.scalar5 hDLe2.1 h2 h1
  obtain ⟨c₃, hc₃, hk₃⟩ := exists_bounded_power_basis_coeffs hIndexJ hC₁ hDegreeBound D.primElt (replicatedSquareIndex.s / D.s) hD.2.1 h3 h4
  obtain ⟨n, N, hn, hLeading, hDenHeightNonneg, hApprox22⟩ :=
    exists_common_denominator_height_bounds (Sum.elim c₁ (Sum.elim c₂ c₃)) B
      (by rintro (k | k | k); exacts [hk₁ k, hk₂ k, hk₃ k])
  have hcard :
      (Fintype.card (Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L)) : ℝ) + 1 ≤
        3 * d + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have a1 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hRankAux2
    have a2 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hDegreeBound
    linarith
  refine ⟨encodePowerBasisCoefficients n N, ⟨hn, ?_, ?_, ?_⟩, ?_⟩
  · exact power_basis_expansion_of_rat_coeffs hc₁ fun k => hLeading (Sum.inl k)
  · exact power_basis_expansion_of_rat_coeffs hc₂ fun k => hLeading (Sum.inr (Sum.inl k))
  · exact power_basis_expansion_of_rat_coeffs hc₃ fun k => hLeading (Sum.inr (Sum.inr k))
  · have hfin : (3 * d + 1 : ℝ) * B =
        (3 * d + 1) * (max C₁ 0 * (2 * d * max C₀ 0 + 1)) * (normalizedLogHeight3 t + 1) := by
      rw [hBDef4]; ring
    rintro (u | i)
    · calc ArithmeticCore.integerLogHeight n ≤ _ := hDenHeightNonneg
        _ ≤ (3 * d + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
        _ = _ := hfin
    · calc ArithmeticCore.integerLogHeight (N i) ≤ _ := hApprox22 i
        _ ≤ (3 * d + 1) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = _ := hfin

end ArithmeticCore.AbelianHeights2
