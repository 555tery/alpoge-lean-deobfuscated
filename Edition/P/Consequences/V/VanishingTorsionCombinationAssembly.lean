/- Reading edition
Combines polarization, analyticity, lattice avoidance, pigeonhole and Taylor smallness to
produce a nonzero integer combination of torsion coefficient vectors whose auxiliary
function vanishes to order T.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open StatementData Real Matrix
open scoped Classical

namespace VanishingCombinationAssembly

lemma bilinearCombination_linear_sum {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    bilinearCombination G G' (∑ k, b k • c k) t s = ∑ k, b k * bilinearCombination G G' (c k) t s := by
  unfold bilinearCombination
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma norm_omega_one_pos (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma halfPeriod_add_torsion_not_mem (hNormAux : ShiftedHalfPeriodNotInLattice) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : IsReducedPeriodPair Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + torsionLift Λ a ∉ Λ.lattice := by
  have h := hNormAux p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end VanishingCombinationAssembly

open VanishingCombinationAssembly in
theorem vanishing_combination_assembly : VanishingCombinationAssembly := by
  intro formHeight2 hAn hNormAux hMainApp hCS hSumMul hInvariant hConstruct2 p _ Λ N T l c hp3 hl hΛ hDivBound
      hω hLabelBound hT hTPow5 hN hTAux hper hc hGapLe
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hLamBound2 : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have hYBound2 : l ≤ l ^ 7 := le_self_pow₀ hLamBound2 (by norm_num)
  obtain ⟨S, G, hG⟩ := hConstruct2 p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) hYBound2 hDivBound (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := hConstruct2 p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) hYBound2 hDivBound (Or.inr rfl)
  have hC : IsDampedWpFamily Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : IsDampedWpFamily Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := norm_omega_one_pos Λ
  set M := stripSupBound p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (gridSize l T) × Fin (2 * T) → Fin N → ℂ := fun ij k =>
    bilinearCombination G G' (c k) ((ij.1 : ℕ) / gridSize l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (ij.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ ij k, ‖u ij k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro ij k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (ij.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((ij.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((ij.1 : ℕ) : ℂ) / ((gridSize l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have hLeOne : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, stripSupBound]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ ij, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u ij k‖ ≤ M := by
    intro ij
    have h1 : ∑ k, ‖u ij k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u ij k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu ij k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, stripSupBound, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (gridSize l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hSumMul p N T l ‖Λ.ω₁‖ hp3 hl hw hω hLabelBound hT hTPow5 hN hTAux
  obtain ⟨b, hNonneg6, hMulAux6, hbu⟩ := hMainApp N (2 ^ T) _ u M ε hε0 (hLeOne.trans hM1) hsum hcard
  refine ⟨b, hNonneg6, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have hBetaT2 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := hMulAux6 k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have hPeriodic9 : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have hCoeffBound32 : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hBetaT2 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have hThreeCases : ∀ i < gridSize l T, ∀ j < 2 * T, ‖bilinearCombination G G' c' ((i : ℕ) / gridSize l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', bilinearCombination_linear_sum]
    exact this
  have hSmallAux := hInvariant p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω hLabelBound hT hTPow5 hN hC hC'
      hPeriodic9 hCoeffBound32 hThreeCases
  have hZeroTerm : ∀ a ≤ T, ∀ k < T, torsionDirectionalDeriv Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases hGapLe b hMulAux6 a ha k hk with h | h
    · exact h
    · exact absurd (hSmallAux a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (weightedWeierstrassPProductSum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => halfPeriod_add_torsion_not_mem hNormAux p Λ hodd hΛ i a
  exact formHeight2 (weightedWeierstrassPProductSum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => hZeroTerm a (by omega) k hk) v

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
