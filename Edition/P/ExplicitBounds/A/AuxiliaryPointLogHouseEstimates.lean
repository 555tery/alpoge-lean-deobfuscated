/- Reading edition
Combines arithmetic inequalities among explicit constants with logarithmic house bounds
for each coordinate to show the auxiliary point is a common zero with controlled size.
-/

import P.ExplicitBounds.A.AuxiliaryPointAssignmentSetup

section
noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore MvPolynomial WeightBudget
section Field
variable {F : Type} [Field F] [NumberField F]

private theorem eval_assignment_relation_eq_zero {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞
    F)) (matrixIndex : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : MatrixMultiIndex N q (importedKappa5 N t) → 𝓞 F)
    (y' : MatrixMultiIndex N q (importedKappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : MatrixMultiIndex N q (importedKappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ importedKappa5 N t * ∑ j, B g.1 i j * y b j = upperUnit g ^ (g.2 i : ℕ) * y' (g, i,
        b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, upperUnit g' ^ multiIndexProductExponent N q t g' = (M : 𝓞 F) ^ importedKappa15 N q t)
    (h₁ : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (shiftCoeff2 :
        𝓞 F) * signedMaximalMinor y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : MultiIndexRelationIndex N q d (importedKappa5 N t)) :
    eval (auxiliaryAssignment B matrixIndex y ε θ upperUnit y' A a cc gg s₀ t₀) (specializedRelations N q d t
        (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂
        x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [specializedRelations, multiIndexRelations, matrixRowLinearForm2, auxiliaryAssignment]
  · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment]
  · fin_cases k
    · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment]
    · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment]
  · simp only [specializedRelations, multiIndexRelations, matrixRowLinearForm2, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X,
      auxiliaryAssignment]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [specializedRelations, multiIndexRelations, productExceptIndex, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
        map_pow, map_sum,
        map_prod, eval_C, eval_X, auxiliaryAssignment]
      exact sub_eq_zero.2 hA
    · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment, eval_minor_poly_eq_residue_sum, h₁]
    · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment, eval_minor_poly_eq_residue_sum, h₂]
    · simp [specializedRelations, multiIndexRelations, auxiliaryAssignment, hb]

end Field

private theorem inv_two_kappa_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (importedKappa13 N q d t : ℝ)) ∧ 1 / (2 * (importedKappa13 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (importedKappa13 N q d t : ℝ)) * importedKappa13 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (importedKappa13 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ importedKappa13 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem N_mul_kappa_le_kappa {N q d t : ℕ} (hd : 1 ≤ d) : N * importedKappa8 N q ≤ importedKappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * importedKappa8 N q ≤ 2 * d * N ^ 2 * importedKappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ importedKappa11 N q d t := Nat.le_succ _

private theorem kappa_term_le_kappa (N q d t : ℕ) : 2 * d * N ^ 2 * importedKappa9 N q t ≤ importedKappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem two_d_N_le_kappa {N q d t : ℕ} : 2 * d * N ≤ importedKappa11 N q d t := by
  have hs : 1 ≤ importedKappa9 N q t + importedKappa8 N q := by unfold importedKappa8; omega
  have h1 : N ≤ N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (importedKappa9 N q t + importedKappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := by ring
    _ ≤ importedKappa11 N q d t := Nat.le_succ _

private theorem linear_le_kappa {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ importedKappa21 N q d t := by
  have hA : 2 * d * N ≤ importedKappa11 N q d t := two_d_N_le_kappa
  unfold importedKappa21
  nlinarith [Nat.zero_le (importedKappa11 N q d t * importedKappa13 N q d t),
    Nat.zero_le (importedKappa15 N q t * importedKappa20 N q t * (8 * d * N + 8))]

private theorem index_bound_le_imported_kappa15 {N q t : ℕ} (g : MatrixMultiIndex N q (importedKappa5 N t)) :
    multiIndexProductExponent N q t g ≤ importedKappa15 N
    q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * importedKappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, importedKappa5 N t := Finset.sum_le_sum fun i _ =>
           Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * importedKappa5 N t := by simp
  unfold multiIndexProductExponent importedKappa15
  calc importedKappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - importedKappa8 N q ≤ importedKappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ importedKappa9 N q t * (N * importedKappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = importedKappa9 N q t * N * importedKappa5 N t := by ring

private theorem degree_sum_le_kappa {N q t : ℕ} (hN : 1 ≤ N) : N * N + importedKappa6 N q + N * importedKappa5 N t ≤ importedKappa15 N
    q t := by
  have hs : importedKappa6 N q + 4 ≤ importedKappa8 N q := by unfold importedKappa8; omega
  have hr : 0 < importedKappa5 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN)
      (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < importedKappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (importedKappa8 N q * importedKappa5 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : importedKappa6 N q ≤ N * N * (importedKappa8 N q * importedKappa5 N t) :=
    le_trans (by omega : importedKappa6 N q ≤ importedKappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have hNKappaFiveBound : N * importedKappa5 N t ≤ N * N * (importedKappa8 N q * importedKappa5 N t) :=
    calc N * importedKappa5 N t ≤ N * importedKappa5 N t * (N * importedKappa8 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN
           hs1)
      _ = N * N * (importedKappa8 N q * importedKappa5 N t) := by ring
  unfold importedKappa15 importedKappa9
  calc N * N + importedKappa6 N q + N * importedKappa5 N t ≤ 3 * (N * N * (importedKappa8 N q * importedKappa5 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (importedKappa8 N q * importedKappa5 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * importedKappa8 N q * (t + 1) * N * importedKappa5 N t := by ring

private theorem log_terms_le_combined_constant (parameterBound2 cN growthBound3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤
    N) {L hh x₀ x₁ : ℝ}
    (hOneLeHeight2 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ growthBound3 N q d t u * hh) :
    1 + (N : ℝ) * N + ((importedKappa13 N q d t + 1 : ℕ) : ℝ) * d + (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * importedKappa5
        N t) + L +
      ((importedKappa5 N t + importedKappa15 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ importedKappa23 parameterBound2 cN
          growthBound3 N q d t u * hh := by
  have hg := degree_sum_le_kappa (q := q) (t := t) hN
  have hKappaSumBound : N * N + (importedKappa13 N q d t + 1) * d + importedKappa6 N q + N * importedKappa5 N t + 1 +
      (importedKappa5 N t + importedKappa15 N q t) * cN N q d t u + growthBound3 N q d t u ≤
          importedKappa23 parameterBound2 cN growthBound3 N q d t u := by
    unfold importedKappa23
    nlinarith [Nat.zero_le (importedKappa13 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((importedKappa15 N q t + importedKappa5 N t + importedKappa13 N q d t * d + d) * growthBound3 N q d t u),
      Nat.zero_le ((importedKappa15 N q t + importedKappa5 N t + importedKappa13 N q d t * d + d + 4) * parameterBound2 N q d t u)]
  have hGroupedKappaBound : ((N * N + (importedKappa13 N q d t + 1) * d + importedKappa6 N q + N * importedKappa5 N t + 1 +
      (importedKappa5 N t + importedKappa15 N q t) * cN N q d t u + growthBound3 N q d t u : ℕ) :
          ℝ) ≤ importedKappa23 parameterBound2 cN growthBound3 N q d t u
          := by
    exact_mod_cast hKappaSumBound
  push_cast at hGroupedKappaBound ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((importedKappa13 N q d t : ℝ) + 1) * d + importedKappa6 N q + N * importedKappa5 N t := by
      positivity
  have hMulBound21 := le_mul_of_one_le_right hC hOneLeHeight2
  have hKappaSumMulBound := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (importedKappa5 N t : ℝ) + importedKappa15 N q t)
  have hMulHeightBound := mul_le_mul_of_nonneg_right hGroupedKappaBound (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem factorial_le_exp_sq (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem slot_weight_le_five_sq {N q d t : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {commonBound : ℝ} (hNLeBound : (N : ℝ) ≤ commonBound) (hKappaElevenLe : (importedKappa11 N q d t :
        ℝ) ≤ commonBound) (heR : (importedKappa13 N q d t : ℝ) ≤ commonBound)
    (hKappaTwentyOneLe : (importedKappa21 N q d t : ℝ) ≤ commonBound) (hTenLeBound : 10 ≤ commonBound) (l :
        MultiIndexPresentationVariable N q d (importedKappa5 N t)) :
    multiIndexVariableWeight N q d t c' h' l ≤ 5 * commonBound ^ 2 := by
  have hKappaElevenNonneg : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ importedKappa13 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := inv_two_kappa_bounds N q d t
  have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hNonneg19 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hKappaProductBound2 : (importedKappa11 N q d t : ℝ) * importedKappa13 N q d t ≤ commonBound ^ 2 := by
    rw [sq]; exact mul_le_mul hKappaElevenLe heR he0 (by linarith)
  have hLeSq : commonBound ≤ commonBound ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (importedKappa11 N q d t : ℝ) + 1 / (2 * importedKappa13 N q d t) ≤ _
    nlinarith
  · show 2 * (importedKappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * importedKappa13 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (importedKappa11 N q d t : ℝ) - (importedKappa9 N q t * ∑ i, c' ρ i + N * importedKappa8 N q) +
      1 / (2 * importedKappa13 N q d
      t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ importedKappa9 N q t := Nat.cast_nonneg _
    have hLeKappaEleven : ((2 * d * N ^ 2 * importedKappa9 N q t : ℕ) : ℝ) ≤ importedKappa11 N q d t := by
        exact_mod_cast kappa_term_le_kappa N q d t
    push_cast at hLeKappaEleven
    have hMulBound21 := mul_le_mul_of_nonneg_left hs hl
    have hNKappaEightNonneg : (0 : ℝ) ≤ (N : ℝ) * importedKappa8 N q := by positivity
    nlinarith
  · show (importedKappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (importedKappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (importedKappa21 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (importedKappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (importedKappa11 N q d t : ℝ) + 1 / (2 * importedKappa13 N q d t)) * importedKappa13 N q d t +
        2 * importedKappa11 N q d t ≤ _
      nlinarith
    · show (importedKappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (importedKappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (importedKappa21 N q d t : ℝ) ≤ _
      nlinarith

private theorem slot_weight_le_kappa {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : MultiIndexPresentationVariable N q d (importedKappa5 N t)) : multiIndexVariableWeight N q d t c' h' l ≤
        importedKappa22 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, hPowerLowerBound⟩ := imported_kappa22_base_lower_bounds N q d t u
  have hScaledSqLeFourth : 5 * importedKappa22Base N q d t u ^ 2 ≤ 20 * importedKappa22Base N q d t u ^ 4 := by
    have : importedKappa22Base N q d t u ^ 2 ≤ importedKappa22Base N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by
        norm_num)
    omega
  have hKappaUpperBound : 5 * (importedKappa22Base N q d t u : ℝ) ^ 2 ≤ importedKappa22 N q d t u := by
    exact_mod_cast hScaledSqLeFourth.trans (twenty_mul_pow_four_le_imported_kappa22 N q d t u)
  exact (slot_weight_le_five_sq hN hOneLeD6 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by
      exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast hPowerLowerBound) l).trans hKappaUpperBound

private theorem poly_le_twenty_pow_four {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤
    B) (he : e ≤ B)
    (hPowerLowerBound : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have hBSqLeCube : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have hBCubeLeFourth : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem degree_count_le_kappa (N q d t u : ℕ) :
    d * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 1 + 2 * importedKappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N +
        N) ≤
      importedKappa22 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, hPowerLowerBound⟩ := imported_kappa22_base_lower_bounds N q d t u
  exact (poly_le_twenty_pow_four hN hq hd hA he hPowerLowerBound).trans (twenty_mul_pow_four_le_imported_kappa22 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem logHouse_mul_prod_pow_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hIndexJ : 0 ≤ J) {ψ : 𝓞 F} {upperUnit : MatrixMultiIndex N
    q (importedKappa5 N t) → 𝓞 F}
    (hψ : HeightElimination.logHouse ψ ≤ ((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) *
        importedKappa13 N q d t + 2 * importedKappa11 N q d t) * J)
    (hu : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ (8 * d * N + 8) * J) :
    HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ multiIndexProductExponent N q t g) ≤ (importedKappa21 N q d t : ℝ) * J := by
  have hsum : ∑ g, HeightElimination.logHouse (upperUnit g ^ multiIndexProductExponent N q t g) ≤
      (importedKappa20 N q t : ℝ) * importedKappa15 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, HeightElimination.logHouse (upperUnit g ^ multiIndexProductExponent N q t g)
        ≤ ∑ _g : MatrixMultiIndex N q (importedKappa5 N t), (importedKappa15 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (log_house_pow_le _ _).trans (mul_le_mul (by
              exact_mod_cast index_bound_le_imported_kappa15 g)
            (hu g) (log_house_nonneg2 _) (Nat.cast_nonneg _))
      _ = (importedKappa20 N q t : ℝ) * importedKappa15 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [MatrixMultiIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, importedKappa20]
          push_cast
          ring
  have hle := (log_house_mul_le ψ _).trans (add_le_add hψ ((log_house_prod_le_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := inv_two_kappa_bounds N q d t
  have hw : ((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) * importedKappa13 N q d t + 2 *
      importedKappa11 N q d t : ℝ) +
      (importedKappa20 N q t : ℝ) * importedKappa15 N q t * (8 * d * N + 8) ≤ importedKappa21 N q d t := by
    unfold importedKappa21
    push_cast
    have hKappaElevenNonneg : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ importedKappa13 N q d t := Nat.cast_nonneg _
    have hKappaProductBound2 : (0 : ℝ) ≤ importedKappa11 N q d t * importedKappa13 N q d t := mul_nonneg hKappaElevenNonneg he0
    have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ multiIndexProductExponent N q t g)
      ≤ ((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) * importedKappa13 N q d t + 2 * importedKappa11 N q d t) * J +
        (importedKappa20 N q t : ℝ) * importedKappa15 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * importedKappa11 N q d t + 1 / (2 * importedKappa13 N q d t)) * importedKappa13 N q d t + 2 * importedKappa11 N q d t : ℝ) +
        (importedKappa20 N q t : ℝ) * importedKappa15 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (importedKappa21 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hIndexJ

private theorem logHouse_assignment_le_weight {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD6 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {matrixIndex2 : InfinitePlace F → Fin q} {y : Fin (N - 1) →
        Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ
        : 𝓞 F}
    (hIndexJ : 0 ≤ J) (hI : InfinitePlaceAuxiliaryData N q d t B matrixIndex2 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {upperUnit : MatrixMultiIndex N q (importedKappa5 N
        t) → 𝓞 F}
    {y' : MatrixMultiIndex N q (importedKappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : MatrixMultiIndex N q (importedKappa5 N t) → 𝓞 F} {M
        : ℤ}
    (hF : FinitePlaceAuxiliaryData N q d t B T a y o J upperUnit y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {shiftCoeff2 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : SignedMinorAuxiliaryData N q d t u y o' J j₁ j₂ shiftCoeff2 M₀ a' cc gg s₀ t₀ h') (l :
        MultiIndexPresentationVariable N q d (importedKappa5 N t)) :
    HeightElimination.logHouse (auxiliaryAssignment B (liftedSlotIndex num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀ l) ≤
      multiIndexVariableWeight N q d t (liftedExponents num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLeKappaTwentyOne : ((8 * d * N + 8 : ℕ) : ℝ) ≤ importedKappa21 N q d t := by
      exact_mod_cast linear_le_kappa (q := q) (t := t) (by omega)
  push_cast at hLeKappaTwentyOne
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show HeightElimination.logHouse (y b i) ≤ 2 * J
    have hInvEightNLeOne : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hYHeight b i]
  · exact hI.epsilonHeightLe ρ
  · show HeightElimination.logHouse (ε ρ * ∑ j, B (liftedSlotIndex num matrixIndex2 ρ) i j * y b j) ≤
      (2 * importedKappa11 N q d t + liftedExponents num c ρ i + 1 / (2 * importedKappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [lifted_slot_index_apply hI.inj, lifted_exponents_apply hI.inj]
      exact hI.hEpsCombHeight w i b
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero, lifted_exponents_of_not_mem_range c hρ, add_zero]
      exact mul_nonneg (by positivity) hIndexJ
  · show HeightElimination.logHouse (ε ρ * θ) ≤
      (3 * importedKappa11 N q d t - (importedKappa9 N q t * ∑ i, liftedExponents num c ρ i + N * importedKappa8 N q) +
          1 / (2 * importedKappa13 N q d
          t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [lifted_exponents_apply hI.inj]
      exact hI.hEpsThetaHeight w
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero]
      simp only [lifted_exponents_of_not_mem_range c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * importedKappa8 N q : ℕ) : ℝ) ≤ importedKappa11 N q d t := by
          exact_mod_cast N_mul_kappa_le_kappa (t := t) hOneLeD6
      push_cast at hA
      have t0 := (inv_two_kappa_bounds N q d t).1
      have hKappaElevenNonneg : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hIndexJ
  · show HeightElimination.logHouse (upperUnit g) ≤ (importedKappa21 N q d t : ℝ) * J
    exact (hF.huHeight g).trans (mul_le_mul_of_nonneg_right hLeKappaTwentyOne hIndexJ)
  · exact hF.yPrimeHeightLe x
  · exact hF.hAHeight g
  · fin_cases k
    · exact hI.hThetaHeight
    · exact hI.scaledThetaHeightLe
    · exact logHouse_mul_prod_pow_le (by omega) hIndexJ hI.scaledThetaHeightLe hF.huHeight
    · exact hP.haHeight
    · exact hP.ccHeightLe
    · exact hP.hgHeight
    · exact hP.sZeroHeightLe
    · exact hP.tZeroHeightLe

private theorem logHouse_det_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    HeightElimination.logHouse (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixFamilyHouse B) := by
  have hScalePos : 0 < matrixFamilyHouse B := lt_of_lt_of_le one_pos (one_le_matrix_house_bound B)
  have hLogScaleNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrix_house_bound B)
  refine log_house_le_of_house_le_exp _ (by positivity) ?_
  have h := WeightBudget.house_det_le_factorial_mul_pow3 (B f) (fun i j => house_entry_le_matrix_house_bound B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixFamilyHouse B)) N, Real.exp_log hScalePos]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_sq N) (pow_nonneg hScalePos.le _)

end Field

theorem auxiliary_point_construction : ArithmeticSolutionAssembly := by
  intro parameterBound2 cN growthBound3 hInfLemma hFinLemma hPairing hPairingBound hPairingAux hIndexBound N
      q d t u hN F _ _ hd B hB T matrixIndex2 fF y hli c a
      J hc1 hcLower5
    hAction4 hUpperBound hLogTBound hValEq hinf hfin hvol hIndexJ ξ hξ hXiYRel hXiYProp
  have hOneLeD6 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrix_house_bound B)
  have hOneLeHeight2 : 1 ≤ matrixDiscriminantHeight B := by unfold matrixDiscriminantHeight; linarith
  have hLogBLeSubOne : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B - 1 := by unfold matrixDiscriminantHeight; linarith
  have hY : parameterBound2 N q d t u + cN N q d t u + growthBound3 N q d t u + 1 ≤
      importedKappa23 parameterBound2 cN growthBound3 N q d t u := by
    unfold importedKappa23; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFourLeKappaTwentyThree : 4 ≤ importedKappa23 parameterBound2 cN growthBound3 N q d t u := by
    unfold importedKappa23
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ importedKappa23 parameterBound2 cN growthBound3 N q d t u →
      (k : ℝ) * matrixDiscriminantHeight B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hIndexJ
  have hFourLeJ : 4 ≤ J := by
    have hFourLeKappaCast : (4 : ℝ) ≤ importedKappa23 parameterBound2 cN growthBound3 N q d t u := by exact_mod_cast
        hFourLeKappaTwentyThree
    nlinarith
  have hJNonneg : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := hInfLemma N q d t u hN F hd B hB matrixIndex2 y hli c J hc1 hcLower5 hinf (hcF _ (by
      omega))
  obtain ⟨upperUnit, y', A, M, hF⟩ :=
    hFinLemma N q d t u hN F hd B hB T fF y hli a J hAction4 hUpperBound hLogTBound hValEq hfin hI.hYHeight (hcF _ (by
        omega))
  obtain ⟨j₁, j₂, shiftCoeff2, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    hPairing N q d t u hN F hd B y hli J hI.hYHeight (hcF _ (by omega)) ξ hξ hXiYRel hXiYProp
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hDenomPos : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhNonneg : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hDenomPos.le hneg.le
    linarith [hP.h_pos]
  have hLogHeightMLe : ArithmeticCore.integerLogHeight M ≤ J := hF.hMHeight2.trans (hcF _ (by omega))
  have hLogHeightMZeroLe : ArithmeticCore.integerLogHeight M₀ ≤ J := hP.mZeroHeightLe.trans (hcF _ (by omega))
  have hsize := logHouse_assignment_le_weight hN hOneLeD6 hJNonneg hI hF hP
  refine ⟨auxiliaryAssignment B (liftedSlotIndex num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀, liftedSlotIndex num matrixIndex2,
      M, M₀, shiftCoeff2, j₁, j₂,
    liftedExponents num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      hbHeight := lifted_exponents_bounds num hc1 hcLower5
      hb := hhNonneg
      hShiftLe3 := hP.hShiftLe3
      hIndexNe4 := hP.hIndexNe4
      sum_product_of_injective_placement := ?_
      ne := ?_
      small := ?_ }
  · exact eval_assignment_relation_eq_zero B (liftedSlotIndex num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀ M M₀ shiftCoeff2 j₁ j₂
      hF.hScaledEq3 hF.sumProdEqPower
      hP.hFirstEq3 hP.hCombEq hP.bezoutIdentity
  · intro x m
    refine log_house_le_of_house_le_exp _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_coeffHouseSum _ m).trans ((polynomial_norm_le_twice_coeff_bound hN B
        (liftedSlotIndex num matrixIndex2) M M₀ shiftCoeff2
        hP.hShiftLe3 j₁ j₂ x).trans
      ((twice_coeff_bound_le_exp (by omega) B M M₀).trans (Real.exp_le_exp.2
        (log_terms_le_combined_constant parameterBound2 cN growthBound3 (by omega) hOneLeHeight2 hLogBLeSubOne
            hF.hMHeight2 hP.mZeroHeightLe))))
  · exact slot_weight_le_kappa hN hOneLeD6 (lifted_exponents_bounds num hc1 hcLower5) hhNonneg hP.h_le
  · have hKappaUpperBound : ∀ n : ℕ, n ≤ importedKappa22 N q d t u → (n : ℝ) * J ≤ importedKappa22 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
    obtain ⟨hNB, -, hParameterBound, -, -, hwB, hPowerLowerBound⟩ := imported_kappa22_base_lower_bounds N q d t u
    have hDKappaLeKappaTwentyTwo : d * importedKappa21 N q d t ≤ importedKappa22 N q d t u := by
      have := twenty_mul_pow_four_le_imported_kappa22 N q d t u
      have h2 : d * importedKappa21 N q d t ≤ importedKappa22Base N q d t u * importedKappa22Base N q d t u :=
          Nat.mul_le_mul hParameterBound hwB
      have h3 : importedKappa22Base N q d t u * importedKappa22Base N q d t u ≤ importedKappa22Base N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hTwoDNLeKappaTwentyTwo : 2 * d * N ≤ importedKappa22 N q d t u := by
      have := twenty_mul_pow_four_le_imported_kappa22 N q d t u
      have h2 : d * N ≤ importedKappa22Base N q d t u * importedKappa22Base N q d t u := Nat.mul_le_mul hParameterBound hNB
      have h3 : importedKappa22Base N q d t u * importedKappa22Base N q d t u ≤ importedKappa22Base N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : auxiliaryAssignment B (liftedSlotIndex num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀
          (distinguishedPresentationVariable 0) =
          (∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g, upperUnit g ^ multiIndexProductExponent N q t g := rfl
      rw [hz]
      have hφ : HeightElimination.logHouse ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g,
          upperUnit g ^ multiIndexProductExponent N q t g) ≤ (importedKappa21 N q d t
          : ℝ) * J :=
        hsize (MultiIndexPresentationVariable.squareInterp)
      have hNormProductNeZero : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2
          hI.hPowNeZero
      have hu0 : ∀ g, Algebra.norm ℤ (upperUnit g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.uNeZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g, upperUnit g ^ multiIndexProductExponent N q t g) :
          ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (upperUnit g) : ℤ) : ℝ) ^ multiIndexProductExponent N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) : ℝ)| +
          ∑ g, (multiIndexProductExponent N q t g : ℝ) * Real.log |(Algebra.norm ℤ (upperUnit g) : ℝ)| ≤
          ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g,
              upperUnit g ^ multiIndexProductExponent N q t
              g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_integer_log_height _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast hNormProductNeZero)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, hPairingBound N q d t u _ _ _ _ _ J hN hOneLeD6 (by linarith) hvol hI.coefficientBound3
          hF.auxiliary_structure_of_components hsum⟩
      calc ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g,
          upperUnit g ^ multiIndexProductExponent N q t g))
          ≤ d * HeightElimination.logHouse ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ * ∏ g,
              upperUnit g ^ multiIndexProductExponent N q t g) := (hIndexBound d F
              hd _).1
        _ ≤ d * ((importedKappa21 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * importedKappa21 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hKappaUpperBound _ hDKappaLeKappaTwentyTwo
    | succ j =>
      have hz : auxiliaryAssignment B (liftedSlotIndex num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀
          (distinguishedPresentationVariable (j +
          1)) = cc := rfl
      rw [hz]
      have hNormCcNeZero : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.ccNeZero
      refine ⟨?_, hPairingAux N q d t u h' _ J hN hOneLeD6 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_integer_log_height _)) (j + 1) (by omega) hj⟩
      have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg
      calc ArithmeticCore.integerLogHeight (Algebra.norm ℤ cc) ≤ d * HeightElimination.logHouse cc := (hIndexBound d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hKappaUpperBound _ hTwoDNLeKappaTwentyTwo
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M
      * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero)
        hP.hM0NeZero) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.hPowNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.hgNeZero2
    · exact Algebra.norm_ne_zero_iff.2 hP.ccNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hB f)
  · show ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm
      ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ importedKappa22 N q d t u * J
    have h1 := WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ
        gg *
      Algebra.norm ℤ cc) M
    have h4 := WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ) * Algebra.norm ℤ
        gg) (Algebra.norm ℤ cc)
    have h5 := WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ)) (Algebra.norm ℤ
        gg)
    have hDetNormFamily := integer_log_height_prod_le_sum Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hOneLeDCast : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD6
    obtain ⟨-, -, t2⟩ := inv_two_kappa_bounds N q d t
    have hNormProductHeightBound : ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ importedKappa13 N q d t * θ)) ≤
        d * ((2 * importedKappa11 N q d t * importedKappa13 N q d t + 1 + 2 * importedKappa11 N q d t) * J) := by
      refine (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.scaledThetaHeightLe.trans ?_) hdNonneg)
      refine mul_le_mul_of_nonneg_right ?_ hJNonneg
      nlinarith
    have hHeightNormGgLe : ArithmeticCore.integerLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hgHeight hdNonneg)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hHeightNormCcLe : ArithmeticCore.integerLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg)) hdNonneg)
    have hLogBLeJ : Real.log (matrixFamilyHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have hSumHeightDetLe : ∑ f, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((logHouse_det_le B f).trans (by
                have := mul_le_mul_of_nonneg_left hLogBLeJ (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hdNonneg)
        _ = _ := by simp
    have hTotalHeightBound : (d : ℝ) * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 1 + 2 *
        importedKappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ importedKappa22 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (degree_count_le_kappa N q d t u)
      have e : ((d * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 1 + 2 * importedKappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 1 + 2 * importedKappa11 N
              q d t) +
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
    linarith only [h1, h2, h3, h4, h5, hDetNormFamily, hNormProductHeightBound, hHeightNormGgLe, hHeightNormCcLe,
        hSumHeightDetLe, hLogHeightMLe, hLogHeightMZeroLe, e1, e2]

end ArithBounds.SubspaceTheorem2
