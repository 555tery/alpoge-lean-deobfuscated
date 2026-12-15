/- Reading edition
Combines auxiliary data from infinite places, finite places and signed minors to construct
a solution of the specialized polynomial relations with explicit height and norm bounds.
-/

module
public import P.Roth.S.SpecializedRelationCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore MvPolynomial WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

private def slotMatrixIndex {d q : ℕ} (num : InfinitePlace F → Fin d) (archIndex : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  archIndex (Function.invFun num ρ)

open Classical in
private def pulledBackWeights {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem inverseMappedMatrix_apply {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (archIndex : InfinitePlace F → Fin q) (w : InfinitePlace F) : slotMatrixIndex num archIndex (num w) = archIndex w := by
  unfold slotMatrixIndex
  rw [Function.leftInverse_invFun hnum w]

private theorem pulledBackWeights_apply {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : pulledBackWeights num c (num w) i = c w i := by
  unfold pulledBackWeights
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem pulledBackWeights_eq_zero_of_not_mem_range {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : pulledBackWeights num c ρ i = 0 := by
  unfold pulledBackWeights
  rw [if_neg hρ]

private theorem pulledBackWeights_mem_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hcBound3 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ pulledBackWeights num c ρ i ∧ pulledBackWeights num c ρ i ≤ 1 := by
  unfold pulledBackWeights
  split_ifs
  · exact ⟨hcBound3 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def specializationPoint {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : ControlIndex N q (rankBound2 N t) → 𝓞 F)
    (y' : ControlIndex N q (rankBound2 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : ControlIndex N q (rankBound2 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : VariableIndex2 N q d (rankBound2 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (matrixIndex ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => upperUnit g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ approxDenominator N q d t * θ, (∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g,
      a, cc, gg, s₀, t₀] k

private theorem eval_signedMinor {N q d r₁ : ℕ} (z : VariableIndex2 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (signedMinor2 (𝓞 F) j) = signedMinor (fun b i => z (VariableIndex2.y b i)) j := by
  unfold signedMinor2 signedMinor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem eval_specializedRelations_eq_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : ControlIndex N q (rankBound2 N t) → 𝓞 F)
    (y' : ControlIndex N q (rankBound2 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : ControlIndex N q (rankBound2 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ rankBound2 N t * ∑ j, B g.1 i j * y b j = upperUnit g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, upperUnit g' ^ controlExponent N q t g' = (M : 𝓞 F) ^ maxExponent2 N q t)
    (h₁ : (M₀ : 𝓞 F) * signedMinor y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (signedMinor y j₂ + (shiftCoeff2 : 𝓞 F) * signedMinor y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : RelationIndex2 N q d (rankBound2 N t)) :
    eval (specializationPoint B matrixIndex y ε θ upperUnit y' A a cc gg s₀ t₀) (presentationRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [presentationRelations, relationFamily2, linearForm5, specializationPoint]
  · simp [presentationRelations, relationFamily2, specializationPoint]
  · fin_cases k
    · simp [presentationRelations, relationFamily2, specializationPoint]
    · simp [presentationRelations, relationFamily2, specializationPoint]
  · simp only [presentationRelations, relationFamily2, linearForm5, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, specializationPoint]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [presentationRelations, relationFamily2, complementControlMonomial, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, specializationPoint]
      exact sub_eq_zero.2 hA
    · simp [presentationRelations, relationFamily2, specializationPoint, eval_signedMinor, h₁]
    · simp [presentationRelations, relationFamily2, specializationPoint, eval_signedMinor, h₂]
    · simp [presentationRelations, relationFamily2, specializationPoint, hb]

end Field

private theorem inv_two_mul_mem_unit_interval (N q d t : ℕ) :
    0 ≤ 1 / (2 * (approxDenominator N q d t : ℝ)) ∧ 1 / (2 * (approxDenominator N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (approxDenominator N q d t : ℝ)) * approxDenominator N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (approxDenominator N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ approxDenominator N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem mul_logOffset_le_heightParam {N q d t : ℕ} (hd : 1 ≤ d) : N * logOffset2 N q ≤ heightParam2 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * logOffset2 N q ≤ 2 * d * N ^ 2 * logOffset2 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (exponentScale N q t + logOffset2 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ heightParam2 N q d t := Nat.le_succ _

private theorem two_mul_sq_mul_le_heightParam (N q d t : ℕ) : 2 * d * N ^ 2 * exponentScale N q t ≤ heightParam2 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem two_mul_mul_le_heightParam {N q d t : ℕ} : 2 * d * N ≤ heightParam2 N q d t := by
  have hs : 1 ≤ exponentScale N q t + logOffset2 N q := by unfold logOffset2; omega
  have h1 : N ≤ N ^ 2 * (exponentScale N q t + logOffset2 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (exponentScale N q t + logOffset2 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (exponentScale N q t + logOffset2 N q) := by ring
    _ ≤ heightParam2 N q d t := Nat.le_succ _

private theorem eight_mul_add_eight_le_heightCap {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ heightCap N q d t := by
  have hA : 2 * d * N ≤ heightParam2 N q d t := two_mul_mul_le_heightParam
  unfold heightCap
  nlinarith [Nat.zero_le (heightParam2 N q d t * approxDenominator N q d t),
    Nat.zero_le (maxExponent2 N q t * controlCount N q t * (8 * d * N + 8))]

private theorem controlExponent_le_maxExponent {N q t : ℕ} (g : ControlIndex N q (rankBound2 N t)) : controlExponent N q t g ≤ maxExponent2 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * rankBound2 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, rankBound2 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * rankBound2 N t := by simp
  unfold controlExponent maxExponent2
  calc exponentScale N q t * ((∑ i, (g.2 i : ℕ)) - 1) - logOffset2 N q ≤ exponentScale N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ exponentScale N q t * (N * rankBound2 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = exponentScale N q t * N * rankBound2 N t := by ring

private theorem variableCount_le_maxExponent {N q t : ℕ} (hN : 1 ≤ N) : N * N + logSizeBound3 N q + N * rankBound2 N t ≤ maxExponent2 N q t := by
  have hs : logSizeBound3 N q + 4 ≤ logOffset2 N q := by unfold logOffset2; omega
  have hr : 0 < rankBound2 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < logOffset2 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (logOffset2 N q * rankBound2 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : logSizeBound3 N q ≤ N * N * (logOffset2 N q * rankBound2 N t) :=
    le_trans (by omega : logSizeBound3 N q ≤ logOffset2 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have hNKappaFiveBound : N * rankBound2 N t ≤ N * N * (logOffset2 N q * rankBound2 N t) :=
    calc N * rankBound2 N t ≤ N * rankBound2 N t * (N * logOffset2 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (logOffset2 N q * rankBound2 N t) := by ring
  unfold maxExponent2 exponentScale
  calc N * N + logSizeBound3 N q + N * rankBound2 N t ≤ 3 * (N * N * (logOffset2 N q * rankBound2 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (logOffset2 N q * rankBound2 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * logOffset2 N q * (t + 1) * N * rankBound2 N t := by ring

private theorem linear_height_sum_le (cI2 cN cP2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (hOneLeHeight2 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ cP2 N q d t u * hh) :
    1 + (N : ℝ) * N + ((approxDenominator N q d t + 1 : ℕ) : ℝ) * d + (((logSizeBound3 N q : ℕ) : ℝ) * 1 + (N : ℝ) * rankBound2 N t) + L +
      ((rankBound2 N t + maxExponent2 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23_2 cI2 cN cP2 N q d t u * hh := by
  have hg := variableCount_le_maxExponent (q := q) (t := t) hN
  have hKappaSumBound : N * N + (approxDenominator N q d t + 1) * d + logSizeBound3 N q + N * rankBound2 N t + 1 +
      (rankBound2 N t + maxExponent2 N q t) * cN N q d t u + cP2 N q d t u ≤ kappa23_2 cI2 cN cP2 N q d t u := by
    unfold kappa23_2
    nlinarith [Nat.zero_le (approxDenominator N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((maxExponent2 N q t + rankBound2 N t + approxDenominator N q d t * d + d) * cP2 N q d t u),
      Nat.zero_le ((maxExponent2 N q t + rankBound2 N t + approxDenominator N q d t * d + d + 4) * cI2 N q d t u)]
  have hGroupedKappaBound : ((N * N + (approxDenominator N q d t + 1) * d + logSizeBound3 N q + N * rankBound2 N t + 1 +
      (rankBound2 N t + maxExponent2 N q t) * cN N q d t u + cP2 N q d t u : ℕ) : ℝ) ≤ kappa23_2 cI2 cN cP2 N q d t u := by
    exact_mod_cast hKappaSumBound
  push_cast at hGroupedKappaBound ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((approxDenominator N q d t : ℝ) + 1) * d + logSizeBound3 N q + N * rankBound2 N t := by positivity
  have hMulBound21 := le_mul_of_one_le_right hC hOneLeHeight2
  have hKappaSumMulBound := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (rankBound2 N t : ℝ) + maxExponent2 N q t)
  have hMulHeightBound := mul_le_mul_of_nonneg_right hGroupedKappaBound (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_le_exp_sq (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem variableWeightBound_le_five_mul_sq {N q d t : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {commonBound : ℝ} (hNLeBound : (N : ℝ) ≤ commonBound) (hKappaElevenLe : (heightParam2 N q d t : ℝ) ≤ commonBound) (heR : (approxDenominator N q d t : ℝ) ≤ commonBound)
    (hKappaTwentyOneLe : (heightCap N q d t : ℝ) ≤ commonBound) (hTenLeBound : 10 ≤ commonBound) (l : VariableIndex2 N q d (rankBound2 N t)) :
    variableWeightBound N q d t c' h' l ≤ 5 * commonBound ^ 2 := by
  have hKappaElevenNonneg : (0 : ℝ) ≤ heightParam2 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ approxDenominator N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := inv_two_mul_mem_unit_interval N q d t
  have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hNonneg19 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hKappaProductBound2 : (heightParam2 N q d t : ℝ) * approxDenominator N q d t ≤ commonBound ^ 2 := by
    rw [sq]; exact mul_le_mul hKappaElevenLe heR he0 (by linarith)
  have hLeSq : commonBound ≤ commonBound ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (heightParam2 N q d t : ℝ) + 1 / (2 * approxDenominator N q d t) ≤ _
    nlinarith
  · show 2 * (heightParam2 N q d t : ℝ) + c' ρ i + 1 / (2 * approxDenominator N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (heightParam2 N q d t : ℝ) - (exponentScale N q t * ∑ i, c' ρ i + N * logOffset2 N q) + 1 / (2 * approxDenominator N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ exponentScale N q t := Nat.cast_nonneg _
    have hlAux : ((2 * d * N ^ 2 * exponentScale N q t : ℕ) : ℝ) ≤ heightParam2 N q d t := by exact_mod_cast two_mul_sq_mul_le_heightParam N q d t
    push_cast at hlAux
    have hMulBound21 := mul_le_mul_of_nonneg_left hs hl
    have hNKappaEightNonneg : (0 : ℝ) ≤ (N : ℝ) * logOffset2 N q := by positivity
    nlinarith
  · show (heightCap N q d t : ℝ) ≤ _
    nlinarith
  · show (heightCap N q d t : ℝ) ≤ _
    nlinarith
  · show (heightCap N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (heightParam2 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (heightParam2 N q d t : ℝ) + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t ≤ _
      nlinarith
    · show (heightCap N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (heightCap N q d t : ℝ) ≤ _
      nlinarith
    · show (heightCap N q d t : ℝ) ≤ _
      nlinarith

private theorem variableWeightBound_le_totalSize {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : VariableIndex2 N q d (rankBound2 N t)) : variableWeightBound N q d t c' h' l ≤ totalSize N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, hPowerLowerBound⟩ := parameters_le_common_bound N q d t u
  have hScaledSqLeFourth : 5 * masterConst N q d t u ^ 2 ≤ 20 * masterConst N q d t u ^ 4 := by
    have : masterConst N q d t u ^ 2 ≤ masterConst N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hKappaUpperBound : 5 * (masterConst N q d t u : ℝ) ^ 2 ≤ totalSize N q d t u := by
    exact_mod_cast hScaledSqLeFourth.trans (twenty_mul_pow_le_kappa N q d t u)
  exact (variableWeightBound_le_five_mul_sq hN hOneLeD6 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast hPowerLowerBound) l).trans hKappaUpperBound

private theorem polynomial_le_twenty_mul_pow_four {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (hPowerLowerBound : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have hBSqLeCube : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have hBCubeLeFourth : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem relationDegreeSum_le_totalSize (N q d t u : ℕ) :
    d * (2 * heightParam2 N q d t * approxDenominator N q d t + 1 + 2 * heightParam2 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      totalSize N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, hPowerLowerBound⟩ := parameters_le_common_bound N q d t u
  exact (polynomial_le_twenty_mul_pow_four hN hq hd hA he hPowerLowerBound).trans (twenty_mul_pow_le_kappa N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem logHouse_mul_prod_pow_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hIndexJ : 0 ≤ J) {ψ : 𝓞 F} {upperUnit : ControlIndex N q (rankBound2 N t) → 𝓞 F}
    (hψ : HeightElimination.logHouse ψ ≤ ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t) * J)
    (hu : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ (8 * d * N + 8) * J) :
    HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ controlExponent N q t g) ≤ (heightCap N q d t : ℝ) * J := by
  have hsum : ∑ g, HeightElimination.logHouse (upperUnit g ^ controlExponent N q t g) ≤
      (controlCount N q t : ℝ) * maxExponent2 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, HeightElimination.logHouse (upperUnit g ^ controlExponent N q t g)
        ≤ ∑ _g : ControlIndex N q (rankBound2 N t), (maxExponent2 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (log_house_pow_le6 _ _).trans (mul_le_mul (by exact_mod_cast controlExponent_le_maxExponent g)
            (hu g) (logHouse_nonneg2 _) (Nat.cast_nonneg _))
      _ = (controlCount N q t : ℝ) * maxExponent2 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [ControlIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, controlCount]
          push_cast
          ring
  have hle := (log_house_mul_le8 ψ _).trans (add_le_add hψ ((logHouse_prod_le_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := inv_two_mul_mem_unit_interval N q d t
  have hw : ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t : ℝ) +
      (controlCount N q t : ℝ) * maxExponent2 N q t * (8 * d * N + 8) ≤ heightCap N q d t := by
    unfold heightCap
    push_cast
    have hKappaElevenNonneg : (0 : ℝ) ≤ heightParam2 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ approxDenominator N q d t := Nat.cast_nonneg _
    have hKappaProductBound2 : (0 : ℝ) ≤ heightParam2 N q d t * approxDenominator N q d t := mul_nonneg hKappaElevenNonneg he0
    have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ controlExponent N q t g)
      ≤ ((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t) * J +
        (controlCount N q t : ℝ) * maxExponent2 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * heightParam2 N q d t + 1 / (2 * approxDenominator N q d t)) * approxDenominator N q d t + 2 * heightParam2 N q d t : ℝ) +
        (controlCount N q t : ℝ) * maxExponent2 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (heightCap N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hIndexJ

private theorem logHouse_specializationPoint_le {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {archIndex : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (hIndexJ : 0 ≤ J) (hI : InfinitePlaceLiftBounds N q d t B archIndex y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {upperUnit : ControlIndex N q (rankBound2 N t) → 𝓞 F}
    {y' : ControlIndex N q (rankBound2 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : ControlIndex N q (rankBound2 N t) → 𝓞 F} {M : ℤ}
    (hF : FinitePlaceLiftBounds N q d t B T a y o J upperUnit y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {shiftCoeff2 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : MinorRelationBounds N q d t u y o' J j₁ j₂ shiftCoeff2 M₀ a' cc gg s₀ t₀ h') (l : VariableIndex2 N q d (rankBound2 N t)) :
    HeightElimination.logHouse (specializationPoint B (slotMatrixIndex num archIndex) y ε θ upperUnit y' A a' cc gg s₀ t₀ l) ≤
      variableWeightBound N q d t (pulledBackWeights num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hEighthPower : ((8 * d * N + 8 : ℕ) : ℝ) ≤ heightCap N q d t := by exact_mod_cast eight_mul_add_eight_le_heightCap (q := q) (t := t) (by omega)
  push_cast at hEighthPower
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show HeightElimination.logHouse (y b i) ≤ 2 * J
    have hInvEightNLeOne : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hYHeight b i]
  · exact hI.hEpsHeight ρ
  · show HeightElimination.logHouse (ε ρ * ∑ j, B (slotMatrixIndex num archIndex ρ) i j * y b j) ≤
      (2 * heightParam2 N q d t + pulledBackWeights num c ρ i + 1 / (2 * approxDenominator N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [inverseMappedMatrix_apply hI.inj, pulledBackWeights_apply hI.inj]
      exact hI.hEpsCombHeight w i b
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero, pulledBackWeights_eq_zero_of_not_mem_range c hρ, add_zero]
      exact mul_nonneg (by positivity) hIndexJ
  · show HeightElimination.logHouse (ε ρ * θ) ≤
      (3 * heightParam2 N q d t - (exponentScale N q t * ∑ i, pulledBackWeights num c ρ i + N * logOffset2 N q) + 1 / (2 * approxDenominator N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [pulledBackWeights_apply hI.inj]
      exact hI.hEpsilonThetaHeight w
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero]
      simp only [pulledBackWeights_eq_zero_of_not_mem_range c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * logOffset2 N q : ℕ) : ℝ) ≤ heightParam2 N q d t := by exact_mod_cast mul_logOffset_le_heightParam (t := t) hOneLeD6
      push_cast at hA
      have t0 := (inv_two_mul_mem_unit_interval N q d t).1
      have hKappaElevenNonneg : (0 : ℝ) ≤ heightParam2 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hIndexJ
  · show HeightElimination.logHouse (upperUnit g) ≤ (heightCap N q d t : ℝ) * J
    exact (hF.uHeightLe g).trans (mul_le_mul_of_nonneg_right hEighthPower hIndexJ)
  · exact hF.yHeightLe x
  · exact hF.aHeightLe g
  · fin_cases k
    · exact hI.hThetaHeight
    · exact hI.hSumPowHeight
    · exact logHouse_mul_prod_pow_le (by omega) hIndexJ hI.hSumPowHeight hF.uHeightLe
    · exact hP.haHeight
    · exact hP.ccHeightLe
    · exact hP.hgHeight
    · exact hP.hsHeight
    · exact hP.htHeight

private theorem logHouse_det_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    HeightElimination.logHouse (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixFamilyHouse B) := by
  have hScalePos : 0 < matrixFamilyHouse B := lt_of_lt_of_le one_pos (one_le_matrixFamilyHouse2 B)
  have hLogScaleNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrixFamilyHouse2 B)
  refine log_house_le_of_house_le_exp5 _ (by positivity) ?_
  have h := house_det_le_factorial_mul_pow5 (B f) (fun i j => house_entry_le_matrixFamilyHouse2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixFamilyHouse B)) N, Real.exp_log hScalePos]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_sq N) (pow_nonneg hScalePos.le _)

end Field

theorem arithmetic_solution_assembly : ArithmeticSolutionReduction := by
  intro cI2 cN cP2 supportFiberLimit truncatedSupportFiber hPairing2 hPairingBound hPairingAux hIndexBound N q d t u hN F _ _ hd B hDetAux4 T archIndex fF2 y hli c a J hc1 hcBound3
    hAction4 hUpperBound hLogTBound hValEq hinf hfin hvol hIndexJ ξ hξ hXiYRel hXiYProp
  have hOneLeD6 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrixFamilyHouse2 B)
  have hOneLeHeight2 : 1 ≤ matrixDiscriminantHeight B := by unfold matrixDiscriminantHeight; linarith
  have hLogBLeSubOne : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B - 1 := by unfold matrixDiscriminantHeight; linarith
  have hY : cI2 N q d t u + cN N q d t u + cP2 N q d t u + 1 ≤ kappa23_2 cI2 cN cP2 N q d t u := by
    unfold kappa23_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFourLeKappaTwentyThree : 4 ≤ kappa23_2 cI2 cN cP2 N q d t u := by
    unfold kappa23_2
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23_2 cI2 cN cP2 N q d t u → (k : ℝ) * matrixDiscriminantHeight B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hIndexJ
  have hFourLeJ : 4 ≤ J := by
    have hFourLeKappaCast : (4 : ℝ) ≤ kappa23_2 cI2 cN cP2 N q d t u := by exact_mod_cast hFourLeKappaTwentyThree
    nlinarith
  have hJNonneg : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := supportFiberLimit N q d t u hN F hd B hDetAux4 archIndex y hli c J hc1 hcBound3 hinf (hcF _ (by omega))
  obtain ⟨upperUnit, y', A, M, hF⟩ :=
    truncatedSupportFiber N q d t u hN F hd B hDetAux4 T fF2 y hli a J hAction4 hUpperBound hLogTBound hValEq hfin hI.hYHeight (hcF _ (by omega))
  obtain ⟨j₁, j₂, shiftCoeff2, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    hPairing2 N q d t u hN F hd B y hli J hI.hYHeight (hcF _ (by omega)) ξ hξ hXiYRel hXiYProp
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hDenomPos : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhNonneg : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hDenomPos.le hneg.le
    linarith [hP.h_pos]
  have hLeading : integerLogHeight M ≤ J := hF.heightLe.trans (hcF _ (by omega))
  have hGenCond : integerLogHeight M₀ ≤ J := hP.hMHeight.trans (hcF _ (by omega))
  have hsize := logHouse_specializationPoint_le hN hOneLeD6 hJNonneg hI hF hP
  refine ⟨specializationPoint B (slotMatrixIndex num archIndex) y ε θ upperUnit y' A a' cc gg s₀ t₀, slotMatrixIndex num archIndex, M, M₀, shiftCoeff2, j₁, j₂,
    pulledBackWeights num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      finalCost := pulledBackWeights_mem_bounds num hc1 hcBound3
      hb := hhNonneg
      hDegreeLe5 := hP.hDegreeLe5
      derivation_det_ne_zero := hP.derivation_det_ne_zero
      sum_product_of_injective_placement := ?_
      ne := ?_
      small := ?_ }
  · exact eval_specializedRelations_eq_zero B (slotMatrixIndex num archIndex) y ε θ upperUnit y' A a' cc gg s₀ t₀ M M₀ shiftCoeff2 j₁ j₂ hF.relation2 hF.sumIdentity
      hP.hFirstEq3 hP.hCombEq hP.bezoutIdentity
  · intro x m
    refine log_house_le_of_house_le_exp5 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_coeff_house_sum2 _ m).trans ((matrix_product_height_bound hN B (slotMatrixIndex num archIndex) M M₀ shiftCoeff2 hP.hDegreeLe5 j₁ j₂ x).trans
      ((matrix_expression_exp_bound (by omega) B M M₀).trans (Real.exp_le_exp.2
        (linear_height_sum_le cI2 cN cP2 (by omega) hOneLeHeight2 hLogBLeSubOne hF.heightLe hP.hMHeight))))
  · exact variableWeightBound_le_totalSize hN hOneLeD6 (pulledBackWeights_mem_bounds num hc1 hcBound3) hhNonneg hP.h_le
  · have hKappaUpperBound : ∀ n : ℕ, n ≤ totalSize N q d t u → (n : ℝ) * J ≤ totalSize N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
    obtain ⟨hNB, -, hParameterBound, -, -, hwB, hPowerLowerBound⟩ := parameters_le_common_bound N q d t u
    have hDKappaLeKappaTwentyTwo : d * heightCap N q d t ≤ totalSize N q d t u := by
      have := twenty_mul_pow_le_kappa N q d t u
      have h2 : d * heightCap N q d t ≤ masterConst N q d t u * masterConst N q d t u := Nat.mul_le_mul hParameterBound hwB
      have h3 : masterConst N q d t u * masterConst N q d t u ≤ masterConst N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hTwoDNLeKappaTwentyTwo : 2 * d * N ≤ totalSize N q d t u := by
      have := twenty_mul_pow_le_kappa N q d t u
      have h2 : d * N ≤ masterConst N q d t u * masterConst N q d t u := Nat.mul_le_mul hParameterBound hNB
      have h3 : masterConst N q d t u * masterConst N q d t u ≤ masterConst N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : specializationPoint B (slotMatrixIndex num archIndex) y ε θ upperUnit y' A a' cc gg s₀ t₀ (alternatingVariable2 0) =
          (∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g := rfl
      rw [hz]
      have hφ : HeightElimination.logHouse ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g) ≤ (heightCap N q d t : ℝ) * J :=
        hsize (VariableIndex2.squareInterp)
      have hPsiNonneg : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.hNonvanish2
      have hu0 : ∀ g, Algebra.norm ℤ (upperUnit g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.huNonzero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (upperUnit g) : ℤ) : ℝ) ^ controlExponent N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) : ℝ)| +
          ∑ g, (controlExponent N q t g : ℝ) * Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| ≤
          integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_integerLogHeight _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast hPsiNonneg)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, hPairingBound N q d t u _ _ _ _ _ J hN hOneLeD6 (by linarith) hvol hI.hExponentBound hF.auxiliary_structure_of_components hsum⟩
      calc integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g))
          ≤ d * HeightElimination.logHouse ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ * ∏ g, upperUnit g ^ controlExponent N q t g) := (hIndexBound d F hd _).1
        _ ≤ d * ((heightCap N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * heightCap N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hKappaUpperBound _ hDKappaLeKappaTwentyTwo
    | succ j =>
      have hz : specializationPoint B (slotMatrixIndex num archIndex) y ε θ upperUnit y' A a' cc gg s₀ t₀ (alternatingVariable2 (j + 1)) = cc := rfl
      rw [hz]
      have hNormCcNeZero : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.ccNeZero
      refine ⟨?_, hPairingAux N q d t u h' _ J hN hOneLeD6 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_integerLogHeight _)) (j + 1) (by omega) hj⟩
      have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg
      calc integerLogHeight (Algebra.norm ℤ cc) ≤ d * HeightElimination.logHouse cc := (hIndexBound d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hKappaUpperBound _ hTwoDNLeKappaTwentyTwo
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero) hP.hMNe) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.hNonvanish2
    · exact Algebra.norm_ne_zero_iff.2 hP.hgNeZero2
    · exact Algebra.norm_ne_zero_iff.2 hP.ccNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hDetAux4 f)
  · show integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ totalSize N q d t u * J
    have h1 := integer_log_height_mul_le5 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := integer_log_height_mul_le5 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := integer_log_height_mul_le5 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := integer_log_height_mul_le5 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := integer_log_height_mul_le5 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ)) (Algebra.norm ℤ gg)
    have hDetNormFamily := integerLogHeight_prod_le_sum Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
    obtain ⟨-, -, t2⟩ := inv_two_mul_mem_unit_interval N q d t
    have b1 : integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ approxDenominator N q d t * θ)) ≤
        d * ((2 * heightParam2 N q d t * approxDenominator N q d t + 1 + 2 * heightParam2 N q d t) * J) := by
      refine (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.hSumPowHeight.trans ?_) hdNonneg)
      refine mul_le_mul_of_nonneg_right ?_ hJNonneg
      nlinarith
    have b2 : integerLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hgHeight hdNonneg)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have first_index_card_le_two_pow_T : integerLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg)) hdNonneg)
    have hLogBLeJ : Real.log (matrixFamilyHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have hFirstBound : ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, integerLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((logHouse_det_le B f).trans (by
                have := mul_le_mul_of_nonneg_left hLogBLeJ (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hdNonneg)
        _ = _ := by simp
    have hTotalHeightBound : (d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + 1 + 2 * heightParam2 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ totalSize N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (relationDegreeSum_le_totalSize N q d t u)
      have e : ((d * (2 * heightParam2 N q d t * approxDenominator N q d t + 1 + 2 * heightParam2 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * heightParam2 N q d t * approxDenominator N q d t + 1 + 2 * heightParam2 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hNonneg19 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hTotalHeightBound hJNonneg
    linarith only [h1, h2, h3, h4, h5, hDetNormFamily, b1, b2, first_index_card_le_two_pow_T, hFirstBound, hLeading, hGenCond, e1, e2]

end ArithmeticCore.Roth2.Subspace2
