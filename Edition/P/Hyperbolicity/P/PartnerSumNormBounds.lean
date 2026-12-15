/- Reading edition
Bounds partner sums of determinant minors by Cauchy–Schwarz against products of squared
norms, and deduces linear independence and two-sided comparisons of Gram determinants with
partner values under given hypotheses.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

namespace ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2

theorem norm_sq_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem minor_pairing_eq_sum_prod {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    partner_orientation_spec l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * columnMinor B p.2) := by
  simp only [partner_orientation_spec, Fintype.sum_prod_type]

theorem norm_sq_mul_minor_norm_sq_eq_sum {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    normSq2 y * normSq2 (columnMinor B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * columnMinor B p.2‖ ^ 2 := by
  simp only [normSq2, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_minor_pairing_sq_le {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖partner_orientation_spec l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (normSq2 y * normSq2 (columnMinor B)) := by
  rw [minor_pairing_eq_sum_prod, norm_sq_mul_minor_norm_sq_eq_sum]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * columnMinor B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * columnMinor B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem linear_independent_of_minor_pairing_ne_zero (hG : GramExistenceAndDeterminantChange) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : ComplexVec (M + 1)}
    {importedIteratedJumpAckermannBound : Fin (n + 1) → ComplexVec (M + 1)}
    (h : partner_orientation_spec c y importedIteratedJumpAckermannBound ≠ 0) : LinearIndependent ℂ importedIteratedJumpAckermannBound := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 importedIteratedJumpAckermannBound
  by_contra hind
  have hg : blockMinGram importedIteratedJumpAckermannBound ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : normSq2 (columnMinor importedIteratedJumpAckermannBound) = 0 := by
    refine le_antisymm ?_ (norm_sq_nonneg _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, columnMinor importedIteratedJumpAckermannBound α = 0 := by
    intro α
    unfold normSq2 at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [partner_orientation_spec, hz])

theorem exists_two_sided_gram_pairing_bound (hG : GramExistenceAndDeterminantChange) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : ComplexVec (M + 1)) (importedIteratedJumpAckermannBound : Fin (n + 1) → ComplexVec (M + 1)) (v : ComplexVec (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, partner_orientation_spec (c i) y importedIteratedJumpAckermannBound = v i * z) →
      (∀ a α, ‖y a * columnMinor importedIteratedJumpAckermannBound α‖ ^ 2 ≤ B a α * normSq2 fun i => v i * z) →
      normSq2 y * blockMinGram importedIteratedJumpAckermannBound ≤ B' * (‖partner_orientation_spec (c 0) y importedIteratedJumpAckermannBound‖ ^ 2 * normSq2 v) ∧
        ‖partner_orientation_spec (c 0) y importedIteratedJumpAckermannBound‖ ^ 2 * normSq2 v ≤ B' * (normSq2 y * blockMinGram importedIteratedJumpAckermannBound) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y importedIteratedJumpAckermannBound v z hNz2 hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 importedIteratedJumpAckermannBound
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : partner_orientation_spec (c 0) y importedIteratedJumpAckermannBound = z := by rw [hc 0, hNz2, one_mul]
  have hzAux2 : normSq2 (fun i => v i * z) = ‖z‖ ^ 2 * normSq2 v := by
    simp only [normSq2, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : normSq2 y * normSq2 (columnMinor importedIteratedJumpAckermannBound) = ((n + 1).factorial : ℝ) * (normSq2 y * blockMinGram importedIteratedJumpAckermannBound) := by
    rw [← hfac]; ring
  have hy := norm_sq_nonneg y
  have hEstimate2 : 0 ≤ blockMinGram importedIteratedJumpAckermannBound := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [norm_sq_nonneg (columnMinor importedIteratedJumpAckermannBound)]
  have hX : 0 ≤ ‖z‖ ^ 2 * normSq2 v := mul_nonneg (by positivity) (norm_sq_nonneg v)
  rw [hz]
  constructor
  · have h1 : normSq2 y * normSq2 (columnMinor importedIteratedJumpAckermannBound) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * normSq2 v) := by
      rw [norm_sq_mul_minor_norm_sq_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [hzAux2]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc normSq2 y * blockMinGram importedIteratedJumpAckermannBound ≤ ((n + 1).factorial : ℝ) * (normSq2 y * blockMinGram importedIteratedJumpAckermannBound) :=
          le_mul_of_one_le_left (mul_nonneg hy hEstimate2) hK
      _ = normSq2 y * normSq2 (columnMinor importedIteratedJumpAckermannBound) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : normSq2 (fun i => v i * z) = ∑ i, ‖partner_orientation_spec (c i) y importedIteratedJumpAckermannBound‖ ^ 2 := by simp only [normSq2, hc]
    have h2 : ‖z‖ ^ 2 * normSq2 v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (normSq2 y * normSq2 (columnMinor importedIteratedJumpAckermannBound)) := by
      rw [← hzAux2, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_minor_pairing_sq_le (c i) y importedIteratedJumpAckermannBound
    calc ‖z‖ ^ 2 * normSq2 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (normSq2 y * blockMinGram importedIteratedJumpAckermannBound) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy hEstimate2)

end ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly
