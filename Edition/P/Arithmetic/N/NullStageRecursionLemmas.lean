/- Reading edition
Shows null stage spaces grow by adding stage submodules, extracts a nonvanishing earlier
stage element, and records threshold monotonicity, card and dual dimension bounds.
-/

import P.Arithmetic.S.StageSubmoduleDefinition
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions
import P.CoordinateModels.W.WittAdditionPullbackVariables

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem null_succ_eq_sup_stage_submodule (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U (j + 1) =
        null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j ⊔ stageSubmodule p n k r τ γ U j :=
  rfl

theorem exists_stage_eval_ne_zero_of_mem_null (p : ℕ) [Fact p.Prime] (r : CoordinateFamily p κ (CoordPolynomial
    (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n) (w : CoordinateFamily p ι (PrimeCoordinates.PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι =>
        n), F ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k r τ γ U j →
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ stageSubmodule p n k r τ γ U i, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNonzero => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNonzero (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNonzero => by
    rw [null_succ_eq_sup_stage_submodule] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hNonneg6 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNonzero (by rw [map_add, h, hNonneg6, add_zero])
      obtain ⟨i, hi, G, hG, hGSpec⟩ := exists_stage_eval_ne_zero_of_mem_null p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hGSpec⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hNonneg6⟩

end chain

section constants
private theorem growth_scale_nonneg (k s j : ℕ) : 0 ≤ growthScale k s j := by
  unfold growthScale quadraticFactor hEvalAux7
  split_ifs
  · exact le_rfl
  · positivity

theorem epsilon_nonneg (k : ℕ) : 0 ≤ hEvalAux7 k := by
  unfold hEvalAux7; positivity

theorem error_threshold_le_stage_error {k s : ℕ} (hθ : 0 < errorThreshold2 k s) (j : ℕ) : errorThreshold2 k s ≤ stageError k s j := by
  unfold stageError
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem error_threshold_le_tail_offset_bound (k s j : ℕ) : errorThreshold2 k s ≤ tailOffsetBound k s j := by
  unfold tailOffsetBound
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => growth_scale_nonneg k s i))
  unfold quadraticFactor; positivity

theorem stageGrowth_mono {k s i j : ℕ} (hij : i ≤ j) : baseSet2 k s i ≤ baseSet2 k s j := by
  unfold baseSet2
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (growth_scale_nonneg k s 1) (epsilon_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * hEvalAux7 k) :=
      div_nonneg (sq_nonneg _) (by have := epsilon_nonneg k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem stageSet_last_eq_univ (hs : 0 < s) : stageSlots2 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | idx5 | cVar | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := cVar.1.isLt; simp only; omega)
  · trivial

theorem card_coordIndex_le (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (CoordIndex (coordinateDepth ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : CoordIndex (coordinateDepth ι κ φ n s) ≃ Σ l, Fin (coordinateDepth ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, coordinateDepth, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_truncatedDual_pos {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep
        (PrimeCoordinates.PrimeFieldClosure p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) ∈ truncatedSpace p dep
      (PrimeCoordinates.PrimeFieldClosure p) N := by
    rw [mem_weight_lt_iff]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [indexWeight] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_indicator_and_unit_weight_of_below {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoordPolynomial K dep}
    (hR : R ∈ weightBelow p dep K 1 (θ * N)) :
    R ∈ weightAtMost p dep K (indicatorWeight2 T) (μ * N) ∧ R ∈ weightAtMost p dep K 1 (μ * N) := by
  have hThetaMulLe : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_weightAtMost_iff]
    intro a ha
    have h1 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
      indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
    linarith [(mem_weight_lt_iff.1 hR) a ha]
  · rw [mem_weightAtMost_iff]
    intro a ha
    linarith [(mem_weight_lt_iff.1 hR) a ha]
end count

end ArithmeticCore.ConstantTuple2
