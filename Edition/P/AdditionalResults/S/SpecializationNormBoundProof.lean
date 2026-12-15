/- Reading edition
Proves the specialization norm bound by combining unit coefficient choices, chordal
distance, determinant height estimates, rank interpolation and product basis spanning for
box polynomials.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem weighted_distance_sum_bound : BinaryPolynomial2 → hErrorNonneg2 → log_det_defect_le_row_heights → exists_common_evaluation_bases → BoxPolynomialBasics → ProductBasisSpansBox → WeightedDistanceSumBound := by
  intro p2 hPrime2 hHelper hPremise hBound transfer7 K L _ _ _ s s' p₀ D n k j Λ U A A' Z Z' α β α' β' hU ⟨g, hg, hgSpec⟩ ⟨g', hg', hgPrimeSpec⟩ hn hj hCond
    hKer hp
  have mem : ∀ p q φ, φ ∈ boxEvalSpan L p q ↔ ∃ G ∈ box p q, ev G = φ := fun p q => (hBound L p q 0 0 0 0).2.2.2.2.2.2.2.2.2.2.2
  have mono : ∀ {p q p' q' φ}, p ≤ p' → q ≤ q' → φ ∈ boxEvalSpan L p q → φ ∈ boxEvalSpan L p' q' := fun hp hq h => by
    obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
    exact (mem _ _ _).2 ⟨G, ⟨hG.1.trans hp, hG.2.trans hq⟩, rfl⟩
  have mul : ∀ {p q p' q' φ ψ}, φ ∈ boxEvalSpan L p q → ψ ∈ boxEvalSpan L p' q' → φ * ψ ∈ boxEvalSpan L (p + p') (q + q') :=
    fun h h' => by
      obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
      obtain ⟨H, hH, rfl⟩ := (mem _ _ _).1 h'
      exact (mem _ _ _).2 ⟨G * H, (hBound L _ _ _ _ G H).1 hG hH, funext fun z => evalEval_mul _ _ _ _⟩
  have hConstMemBox : ∀ (f : L[X]) (p : ℕ), f.natDegree ≤ p → (C f : L[X][X]) ∈ box p 0 := fun f p hf =>
    (hBound L p 0 0 0 _ 0).2.2.2.2.2.1.2 ⟨(natDegree_C _).le, fun l => by rw [coeff_C]; split_ifs <;> simp [hf]⟩
  have pow : ∀ {p φ} (e : ℕ), φ ∈ boxEvalSpan L p p → φ ^ e ∈ boxEvalSpan L (e * p) (e * p) := fun e h => by
    induction e with
    | zero => exact (mem _ _ _).2 ⟨C 1, by simpa using hConstMemBox 1 0 (by simp), funext fun z => by simp [ev]⟩
    | succ e ih => rw [pow_succ, Nat.succ_mul]; exact mul ih h
  have fx : ∀ a b : L, (fun z : L × L => a * z.1 + b) ∈ boxEvalSpan L 1 0 := fun a b =>
    (mem _ _ _).2 ⟨C (C a * X + C b), hConstMemBox _ _ natDegree_linear_le, funext fun z => by
      simp only [ev, evalEval_C, eval_add, eval_mul, eval_C, eval_X]⟩
  have hAffineMem : ∀ a b : L, (fun z : L × L => a * z.2 + b) ∈ boxEvalSpan L 0 1 := fun a b =>
    (mem _ _ _).2 ⟨swap (C (C a * X + C b)), (hBound L 1 0 0 0 _ 0).2.2.2.1.1 (hConstMemBox _ _ natDegree_linear_le),
      funext fun z => by
        have := (hBound L 0 0 0 0 (C (C a * X + C b)) 0).2.2.2.2.2.2.1 z.swap
        rw [Prod.swap_swap] at this
        rw [this]
        simp only [ev, evalEval_C, eval_add, eval_mul, eval_C, eval_X, Prod.fst_swap]⟩
  obtain ⟨z, z', c, hz, hz', d, d', ex⟩ := hPremise L (L × L) (Fin (n ^ 2) × Fin (n ^ 2)) (boxEvalSpan L k k)
    (boxEvalSpan L (k - j * D) (k - j * D)) _ Z Z' (fun φ h => mono (Nat.sub_le _ _) (Nat.sub_le _ _) h)
    (transfer7 L _ k g g' (by rw [← hn]; exact hg) (by rw [← hn]; exact hg')) fun φ h => by
      obtain ⟨G, hG, rfl⟩ := (mem _ _ _).1 h
      exact hKer G hG
  generalize growthRate (boxEvalSpan L (k - j * D) (k - j * D)) Z = r' at ex ⊢
  refine ⟨univ.map z, fun t ht => ?_, univ.map z', fun t ht => ?_, by simp, by simp, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_map.1 ht; exact hz i
  · obtain ⟨i, -, rfl⟩ := mem_map.1 ht; exact hz' i
  generalize growthRate (boxEvalSpan L k k) Z = r at *
  set M : Matrix (Fin r) (Fin r) L := Matrix.of fun i l => (g (c l).1).eval (z i).1 * (g' (c l).2).eval (z i).2 with hM
  set M' : Matrix (Fin r) (Fin r) L := Matrix.of fun i l => (g (c l).1).eval (z' i).1 * (g' (c l).2).eval (z' i).2
    with hM'
  let b : FinitePlace L → L × L → ℝ := fun w t => logChordalDist D w (Λ.p w) ![α w * t.1 + β w, 1] ![α' w * t.2 + β' w, 1]
  have loc : ∀ w ∈ Λ.S, j * (∑ i, b w (z i) - ∑ i, b w (z' i) - ((r : ℝ) - r') * Λ.primeWeight w) ≤
      logDetDefect2 w.1 M + logDetDefect2 w.1 M' := by
    intro w hw
    have wp : 0 < w (Λ.p w : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Λ.prime w hw).ne_zero)
    let pt : Fin r ⊕ Fin r → L × L := Sum.elim z z'
    have gen := fun a b : Fin r ⊕ Fin r → L => p2 L w _ (Λ.prime w hw) (Λ.small w hw) _ a b (by
      have := Λ.hundred_le_lam w hw
      simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    obtain ⟨c₁, h₁⟩ := gen (fun i => α w * (pt i).1 + β w) fun _ => 1
    obtain ⟨c₂, h₂⟩ := gen (fun i => α' w * (pt i).2 + β' w) fun _ => 1
    simp only [mul_one, map_one, add_assoc] at h₁ h₂
    let t₀ : L × L → L := (fun t => α w * t.1 + (β w + c₁)) * fun t => α' w * t.2 + (β' w + c₂)
    let s₀ : L × L → L := (fun t => α w * t.1 + β w) - fun t => α' w * t.2 + β' w
    obtain ⟨c₃, h₃⟩ := gen (fun i => s₀ (pt i) ^ D) fun i => Λ.p w * t₀ (pt i) ^ D
    have m₀' := mul (fx (α w) (β w + c₁)) (hAffineMem (α' w) (β' w + c₂))
    have m₀ : t₀ ∈ boxEvalSpan L 1 1 := m₀'
    have m₁ : s₀ ∈ boxEvalSpan L 1 1 :=
      sub_mem (mono le_rfl zero_le_one (fx (α w) (β w))) (mono zero_le_one le_rfl (hAffineMem (α' w) (β' w)))
    have m₂ := pow j (add_mem (pow D m₁) (Submodule.smul_mem _ (c₃ * Λ.p w) (pow D m₀)))
    have m₃ := pow j (pow D m₀)
    rw [mul_one] at m₂ m₃
    have wt : ∀ i, w (t₀ (pt i)) = max (w (α w * (pt i).1 + β w)) 1 * max (w (α' w * (pt i).2 + β' w)) 1 := fun i => by
      simp only [t₀, Pi.mul_apply, map_mul, h₁ i, h₂ i]
    have hWtPos : ∀ i, 0 < w (t₀ (pt i)) := fun i => by rw [wt]; positivity
    have val : ∀ i, w.1 (((s₀ ^ D + (c₃ * Λ.p w) • t₀ ^ D) ^ j) (pt i) / ((t₀ ^ D) ^ j) (pt i)) =
        Real.exp (j * (b w (pt i) - Λ.primeWeight w)) ∧ 0 ≤ b w (pt i) ∧ b w (pt i) ≤ Λ.primeWeight w := by
      intro i
      have e := hPrime2 L w (α w * (pt i).1 + β w) (α' w * (pt i).2 + β' w) 0
      have e₁ := e.1
      rw [← wt] at e₁
      set x := projectiveDistance w ![α w * (pt i).1 + β w, 1] ![α' w * (pt i).2 + β' w, 1] with hx
      have x0 : 0 ≤ x := by rw [e₁]; exact div_nonneg (apply_nonneg w _) (hWtPos i).le
      have pos : 0 < max 1 (x ^ D / w (Λ.p w : L)) := by positivity
      have q : max 1 (x ^ D / w (Λ.p w : L)) * w (Λ.p w : L) = max (x ^ D) (w (Λ.p w : L)) := by
        rw [max_mul_of_nonneg _ _ wp.le, one_mul, div_mul_cancel₀ _ wp.ne', max_comm]
      have hDiffEqLogMax : b w (pt i) - Λ.primeWeight w = Real.log (max (x ^ D) (w (Λ.p w : L))) := by
        rw [← q, Real.log_mul pos.ne' wp.ne', CongruencePlaces.primeWeight, sub_neg_eq_add]; rfl
      refine ⟨?_, Real.log_nonneg (le_max_left _ _), ?_⟩
      · rw [hDiffEqLogMax, Real.exp_nat_mul, Real.exp_log (by positivity), ← FinitePlace.coe_apply]
        simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [← div_pow, map_pow, map_div₀, h₃ i, map_mul, map_pow, map_pow, ← max_div_div_right (pow_pos (hWtPos i) D).le,
          mul_div_cancel_right₀ _ (pow_pos (hWtPos i) D).ne', ← div_pow, e₁]
        rfl
      · have := Real.log_nonpos (by positivity) (max_le (pow_le_one₀ (n := D) x0 e.2.1) (Λ.small w hw).le)
        linarith
    have J : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have := ex w.1 _ _ (Real.exp (j * ∑ i, (b w (z i) - Λ.primeWeight w)))
      (Real.exp (j * (∑ i, (b w (z' i) - Λ.primeWeight w) + ((r : ℝ) - r') * Λ.primeWeight w)))
      (fun φ h => ⟨mono (by omega) (by omega) (mul m₂ h), mono (by omega) (by omega) (mul m₃ h)⟩)
      (fun i => ⟨pow_ne_zero _ (pow_ne_zero _ (FinitePlace.pos_iff.1 (hWtPos (.inl i)))),
        pow_ne_zero _ (pow_ne_zero _ (FinitePlace.pos_iff.1 (hWtPos (.inr i))))⟩) (Real.exp_pos _)
      (fun I _ => by
        refine le_trans ?_ (prod_congr rfl fun i _ => (val (.inl i)).1).ge
        rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, ← sum_add_sum_compl I]
        refine mul_le_mul_of_nonneg_left (add_le_of_nonpos_right (sum_nonpos fun i _ => ?_)) J
        exact sub_nonpos.2 (val (.inl i)).2.2)
      (fun I hI => by
        refine (prod_congr rfl fun i _ => (val (.inr i)).1).le.trans ?_
        rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp, ← sum_add_sum_compl I, add_assoc]
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) J
        have cc : ((Iᶜ).card : ℝ) = r - r' := by
          have := card_add_card_compl I
          rw [hI, Fintype.card_fin] at this
          rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, cc, sub_add_cancel]
        exact sum_nonneg fun i _ => (val (.inr i)).2.1)
    rw [Real.log_exp, Real.log_exp, transferCost, if_pos (show IsNonarchimedean w.1 from w.add_le), sum_sub_distrib,
      sum_sub_distrib] at this
    linarith
  have row : ∀ t : L × L, t ∈ Z ∨ t ∈ Z' →
      logHeight (fun l => (g (c l).1).eval t.1 * (g' (c l).2).eval t.2) ≤ 4 * n * U := fun t ht => by
    have a := logHeight_mul_le (fun l => (g (c l).1).eval t.1) fun l => (g' (c l).2).eval t.2
    have a₁ := (logHeight_comp_le (fun l => (c l).1) fun a => (g a).eval t.1).trans (hgSpec _ (hCond t ht).1)
    have a₂ := (logHeight_comp_le (fun l => (c l).2) fun a => (g' a).eval t.2).trans (hgPrimeSpec _ (hCond t ht).2)
    exact a.trans ((add_le_add a₁ a₂).trans (le_of_eq (by ring)))
  have hr : r ≤ n ^ 4 := by
    have := Fintype.card_le_of_injective c fun l l' h => by
      by_contra hNonzero
      exact d (Matrix.det_zero_of_column_eq hNonzero fun i => by simp only [hM, Matrix.of_apply, h])
    simp only [Fintype.card_fin, Fintype.card_prod] at this
    exact this.trans (le_of_eq (by ring))
  have hLogRLe : Real.log r ≤ 4 * n := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · refine (Real.log_le_log (by exact_mod_cast h) (show (r : ℝ) ≤ n ^ 4 by exact_mod_cast hr)).trans ?_
      rw [Real.log_pow]
      exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) (by norm_num : (0 : ℝ) ≤ 4)
  have hFinrankLogBound : (finrank ℚ L : ℝ) * (r * Real.log r) ≤ U * (r * (4 * n)) :=
    mul_le_mul hU (by gcongr) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      ((Nat.cast_nonneg _).trans hU)
  have g₁ := (hHelper L r M d).1 Λ.S
  have g₂ := (hHelper L r M' d').1 Λ.S
  have s₁ : ∑ i, logHeight (M i) ≤ ∑ _i : Fin r, 4 * n * U := sum_le_sum fun i _ => row _ (.inl (hz i))
  have s₂ : ∑ i, logHeight (M' i) ≤ ∑ _i : Fin r, 4 * n * U := sum_le_sum fun i _ => row _ (.inr (hz' i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s₁ s₂
  have tot := sum_le_sum loc
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_comm,
    sum_comm (s := Λ.S) (f := fun w i => b w (z' i))] at tot
  rw [sum_map, sum_map]
  refine le_trans tot ?_
  linarith

end TwoEmbeddingInterpolation.Resultant3
