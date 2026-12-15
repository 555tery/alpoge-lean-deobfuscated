/- Reading edition
Uses simultaneous avoidance of small complex linear forms to obtain Bézout coefficients
for powers with controlled embedding norms and logarithmic heights.
-/

module
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

private lemma nat_eq_of_abs_cast_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - b| < 1) : a = b := by
  by_contra hNonzero
  rw [abs_lt] at h
  rcases Nat.lt_or_gt_of_ne hNonzero with hl | hl
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hl
    linarith [h.1]
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hl
    linarith [h.2]

private lemma card_small_linear_combinations_le {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) (z : ι → ℂ) (δ : ℝ)
    (f₀ : ι) (hf₀ : δ ≤ ‖z f₀‖) (hδ : 0 < δ) :
    (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2).card ≤
      (d + 1) ^ (Fintype.card ι - 1) := by
  have hinj : Set.InjOn (fun (c : ι → Fin (d + 1)) (f : {f // f ≠ f₀}) => c f)
      (Finset.univ.filter fun c : ι → Fin (d + 1) => ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ < δ / 2) := by
    intro c hc c' hc' hcc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hoff : ∀ f, f ≠ f₀ → c f = c' f := fun f hf => congrFun hcc ⟨f, hf⟩
    have hdiff : ∑ f, ((c f : ℕ) : ℂ) * z f - ∑ f, ((c' f : ℕ) : ℂ) * z f =
        (((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)) * z f₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single f₀]
      · ring
      · intro f _ hf
        rw [hoff f hf]
        ring
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hlt : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ * ‖z f₀‖ < ‖z f₀‖ := by
      rw [← norm_mul, ← hdiff]
      calc _ ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z f‖ + ‖∑ f, ((c' f : ℕ) : ℂ) * z f‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hc hc'
        _ = δ := by ring
        _ ≤ _ := hf₀
    have hpos : 0 < ‖z f₀‖ := lt_of_lt_of_le hδ hf₀
    have h1 : ‖((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ)‖ < 1 := by
      by_contra h
      push Not at h
      nlinarith
    have hDiffCast : ((c f₀ : ℕ) : ℂ) - ((c' f₀ : ℕ) : ℂ) =
        ((((c f₀ : ℕ) : ℝ) - ((c' f₀ : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hDiffCast, Complex.norm_real, Real.norm_eq_abs] at h1
    have h0 : c f₀ = c' f₀ := Fin.ext (nat_eq_of_abs_cast_sub_lt_one h1)
    funext f
    by_cases hf : f = f₀
    · subst hf
      exact h0
    · exact hoff f hf
  calc _ ≤ (Finset.univ : Finset ({f // f ≠ f₀} → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => by simp) hinj
    _ = (d + 1) ^ (Fintype.card ι - 1) := by
        simp [Finset.card_univ, Fintype.card_subtype_compl]

private lemma exists_coeffs_avoiding_small_forms {E ι : Type} [Fintype E] [Fintype ι] (d : ℕ)
    (hE : Fintype.card E ≤ d) (z : E → ι → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ e, ∃ f, δ ≤ ‖z e f‖) :
    ∃ c : ι → Fin (d + 1), ∀ e, δ / 2 ≤ ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ := by
  classical
  rcases isEmpty_or_nonempty E with hEmpty | ⟨⟨e₀⟩⟩
  · exact ⟨fun _ => 0, fun e => isEmptyElim e⟩
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨(hz e₀).choose⟩
  let goodSet : E → Finset (ι → Fin (d + 1)) := fun e =>
    Finset.univ.filter fun c => ‖∑ f, ((c f : ℕ) : ℂ) * z e f‖ < δ / 2
  have hcard : ∀ e, (goodSet e).card ≤ (d + 1) ^ (Fintype.card ι - 1) := fun e =>
    card_small_linear_combinations_le d (z e) δ (hz e).choose (hz e).choose_spec hδ
  have hlt : (Finset.univ.biUnion goodSet).card < (Finset.univ : Finset (ι → Fin (d + 1))).card := by
    calc _ ≤ ∑ e, (goodSet e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e : E, (d + 1) ^ (Fintype.card ι - 1) := Finset.sum_le_sum fun e _ => hcard e
      _ = Fintype.card E * (d + 1) ^ (Fintype.card ι - 1) := by simp
      _ ≤ d * (d + 1) ^ (Fintype.card ι - 1) := Nat.mul_le_mul_right _ hE
      _ < (d + 1) * (d + 1) ^ (Fintype.card ι - 1) :=
          Nat.mul_lt_mul_of_pos_right (lt_add_one d) (by positivity)
      _ = (d + 1) ^ Fintype.card ι := by
          rw [← pow_succ']
          congr 1
          omega
      _ = _ := by simp
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun e => ?_⟩
  by_contra h
  push Not at h
  exact hc (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)

private lemma log_height_one_nat_cast_le2 {L : Type} [Field L] [NumberField L] (k : ℕ) :
    logHeight₁ (k : L) ≤ finrank ℚ L * Real.log k := by
  have h := logHeight₁_sum_le (K := L) (Finset.range k) (fun _ => (1 : L))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero] at h
  rwa [totalWeight_eq_finrank L] at h

private lemma log_height_one_pair_eq2 {L : Type} [Field L] [NumberField L] (x : L) :
    logHeight ![(1 : L), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

public theorem exists_power_bezout_height_bound : archimedeanBezoutPower := by
  intro d g ι _
  classical
  set n := Fintype.card ι
  refine ⟨g + d + Real.log n + n * d + Real.log (2 * d + 1), ?_⟩
  intro L _ _ hd ω B hBInput hDeltaInput
  set C : ℝ := g + d + Real.log n + n * d + Real.log (2 * d + 1) with hC
  have hLogNNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hLogTwoDNonneg : 0 ≤ Real.log (2 * d + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hCardEmb : Fintype.card (L →+* ℂ) = finrank ℚ L := NumberField.Embeddings.card L ℂ
  have hEpos : 0 < Fintype.card (L →+* ℂ) := by rw [hCardEmb]; exact Module.finrank_pos
  obtain ⟨φ₀⟩ := Fintype.card_pos_iff.1 hEpos
  have hB : 0 ≤ B := by
    obtain ⟨f, hf⟩ := hBInput φ₀
    have := (hf.trans (hDeltaInput φ₀ f))
    rw [Real.exp_le_exp] at this
    linarith
  set δ : ℝ := Real.exp (-B) ^ g with hDeltaDef
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hc⟩ := exists_coeffs_avoiding_small_forms (E := L →+* ℂ) d (hCardEmb.le.trans hd)
    (fun φ f => φ (ω f) ^ g) δ hδ (fun φ => by
      obtain ⟨f, hf⟩ := hBInput φ
      exact ⟨f, by rw [norm_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le hf g⟩)
  set Q : L := ∑ f, ((c f : ℕ) : L) * ω f ^ g with hQ
  have hEmbQ : ∀ φ : L →+* ℂ, φ Q = ∑ f, ((c f : ℕ) : ℂ) * φ (ω f) ^ g := by
    intro φ
    simp [hQ, map_sum, map_mul, map_pow, map_natCast]
  have hEmbQLower : ∀ φ : L →+* ℂ, δ / 2 ≤ ‖φ Q‖ := fun φ => by rw [hEmbQ]; exact hc φ
  have hQNeZero : Q ≠ 0 := by
    intro h
    have := hEmbQLower φ₀
    rw [h, map_zero, norm_zero] at this
    linarith
  have hgLeC : (g : ℝ) ≤ C := by
    rw [hC]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ⟨fun f => ((c f : ℕ) : L) * Q⁻¹, ?_, ?_, ?_⟩
  · calc ∑ f, ((c f : ℕ) : L) * Q⁻¹ * ω f ^ g = (∑ f, ((c f : ℕ) : L) * ω f ^ g) * Q⁻¹ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => by ring
      _ = 1 := by rw [← hQ]; exact mul_inv_cancel₀ hQNeZero
  · intro φ f
    have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
    have hpos : 0 < ‖φ Q‖ := lt_of_lt_of_le (by positivity) (hEmbQLower φ)
    simp only
    rw [map_mul, map_inv₀, map_natCast, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ((c f : ℕ) : ℝ) * ‖φ Q‖⁻¹ ≤ d * (δ / 2)⁻¹ := by
      gcongr
      exact hEmbQLower φ
    have h2 : (d : ℝ) * (δ / 2)⁻¹ ≤ (2 * d + 1) * Real.exp (g * B) := by
      have hDeltaExp : δ * Real.exp (g * B) = 1 := by
        rw [hDeltaDef, ← Real.exp_nat_mul, ← Real.exp_add]
        simp
      have : (δ / 2)⁻¹ = 2 * Real.exp (g * B) := by
        field_simp
        linarith [hDeltaExp]
      rw [this]
      nlinarith [Real.exp_pos (g * B)]
    have h3 : (2 * d + 1) * Real.exp (g * B) ≤ Real.exp (C * (B + 1)) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 * d + 1 by positivity), ← Real.exp_add,
        Real.exp_le_exp]
      have : Real.log (2 * d + 1) ≤ C := by
        rw [hC]
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), (Nat.cast_nonneg g : (0 : ℝ) ≤ g),
          mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      nlinarith
    linarith
  · intro f
    set W : ℝ := (finrank ℚ L : ℝ) with hW
    have hWNonneg : 0 ≤ W := Nat.cast_nonneg _
    have hCoeffHeight : ∀ f, logHeight₁ ((c f : ℕ) : L) ≤ W * d := by
      intro f
      have hcf : ((c f : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.1 (c f).isLt
      calc _ ≤ W * Real.log (c f : ℕ) := log_height_one_nat_cast_le2 _
        _ ≤ W * d := by
          gcongr
          exact (Real.log_le_self (Nat.cast_nonneg _)).trans hcf
    have hQHeight : logHeight₁ Q ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
      calc logHeight₁ Q ≤ totalWeight L * Real.log (Finset.univ : Finset ι).card +
            ∑ f, logHeight₁ (((c f : ℕ) : L) * ω f ^ g) := logHeight₁_sum_le _ _
        _ ≤ W * Real.log n + ∑ f, (W * d + g * logHeight₁ (ω f)) := by
          rw [totalWeight_eq_finrank L, Finset.card_univ]
          gcongr with f
          calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ (ω f ^ g) := logHeight₁_mul_le _ _
            _ ≤ _ := by rw [logHeight₁_pow]; linarith [hCoeffHeight f]
    have hS : ∑ f, (W * d + g * logHeight₁ (ω f)) =
        n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
      simp only [log_height_one_pair_eq2]
      rfl
    have hSumHeightNonneg : 0 ≤ ∑ f', logHeight ![(1 : L), ω f'] :=
      Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hD : 0 ≤ Real.log |(discr L : ℝ)| := by
      apply Real.log_nonneg
      have h := NumberField.discr_ne_zero L
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h
    rw [log_height_one_pair_eq2]
    have hA : logHeight₁ (((c f : ℕ) : L) * Q⁻¹) ≤
        W * d + W * Real.log n + n * (W * d) + g * ∑ f', logHeight ![(1 : L), ω f'] := by
      calc _ ≤ logHeight₁ ((c f : ℕ) : L) + logHeight₁ Q⁻¹ := logHeight₁_mul_le _ _
        _ ≤ _ := by rw [logHeight₁_inv]; linarith [hCoeffHeight f, hQHeight, hS]
    refine hA.trans ?_
    set S := ∑ f', logHeight ![(1 : L), ω f']
    have hDLeC : (d : ℝ) + Real.log n + n * d ≤ C := by
      rw [hC]
      nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    have hCNonneg : 0 ≤ C := le_trans (Nat.cast_nonneg g) hgLeC
    have e1 : (g : ℝ) * S ≤ C * S := mul_le_mul_of_nonneg_right hgLeC hSumHeightNonneg
    have e2 : W * (d + Real.log n + n * d) ≤ W * C := mul_le_mul_of_nonneg_left hDLeC hWNonneg
    have hWCLe : W * C ≤ C * (W * (B + 1)) := by nlinarith [mul_nonneg hCNonneg hWNonneg]
    have hCLogDiscNonneg : 0 ≤ C * Real.log |(discr L : ℝ)| := mul_nonneg hCNonneg hD
    nlinarith

end ArithmeticCore.AbelianHeights2
