/- Reading edition
Establishes a Gram-type bound for coordinate updates of combination systems under
interlacing tails, then specializes it to the scale setup by bounding the resulting error
budget explicitly.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.ExplicitBounds.C.CutoffMomentComparison
import P.Auxiliary.D.DecomposedPairGramEstimates

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

def GramBoundGeneric : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ),
  𝒥.SatisfiesFiberIdentity → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) → 2 * k + 8 ≤ p →
  CoordinateUpdateGramBound (schemeTensor 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) α γ a k
    (η * (n * ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def GramBoundScale : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n),
  (∀ P ∈ scalePrimes W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    CoordinateUpdateGramBound (W.spanningFamily P) (ackermannBound2 W.scale W.sizeSet) α γ a k (W.frameErrorBound k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.frameErrorBound k s ∧
      W.frameErrorBound k s ≤ n * ((ceilLogPow W.exponent3 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.logScale ^ 2)

def GramBoundScaleOfGeneric : Prop := GramBoundGeneric → GramBoundScale

theorem gram_bound_generic : GramBoundGeneric := by
  intro n σ _ _ α γ hNonzero a ha k p _ _ W η Λ 𝒥 l hK hη hJSpec hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hbc, parts⟩ := ElementaryShear.exists_pair_decomposition_of_interlace hNonzero ha
  have dep : ∀ (l : Λ) m, level2 (fun j => ElementaryShear.patchState η Λ a (α, l, j)) (m + 1) ≤
      level2 (fun j => ElementaryShear.patchState η Λ a (γ, l, j)) m := fun l m => by
    rw [ElementaryShear.tail_sum_patch_weights, ElementaryShear.tail_sum_patch_weights]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, schemeTensor 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ElementaryShear.joinedRays E α γ (reduceModPrime (N v))) (ElementaryShear.patchState η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ElementaryShear.exists_digit_decomp_one (N v)
    simpa only [one_mul, ElementaryShear.tensor_eq_comb_patch] using ElementaryShear.comb_update_eq_shear_of_shifted_tail_le
        hE hNonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ElementaryShear.nonempty_lift_int hs
  simp only [label]
  rw [ElementaryShear.tensor_eq_comb_patch, ElementaryShear.tensor_eq_comb_patch,
      ElementaryShear.comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 hβ hχ dep,
    ElementaryShear.norm_sq_comb_eq_triple_form 𝒥 hE, hbc,
    ElementaryShear.combine_fin_eq_point_combine hN fun t => 𝒥.comb (ElementaryShear.joinedRays E α γ t)
        (ElementaryShear.patchState η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ElementaryShear.decomposed_pair_estimate 𝒥 hE hNonzero hK hη hJSpec hl (b := ElementaryShear.patchState η Λ b)
    (fun l m => by simp only [ElementaryShear.importedHeightGapProof, ElementaryShear.tail_sum_patch_weights,
        hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (ElementaryShear.norm_point_combine_le (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      ElementaryShear.norm_comb_patch_le 𝒥 (ElementaryShear.nondegenerate_shear hE hNonzero t) hη hJSpec hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ElementaryShear.log_nonneg2 hη hJSpec)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ElementaryShear.combined_error_le_geometric (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ElementaryShear.card_mul_bound_nonneg hη hJSpec hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem bounds_of_mem {J : ℝ} {P : Nat.Primes} (hP : P ∈ scalePrimes J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold scalePrimes at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem gram_budget_bounds {n k t J lam ackermannBound2 m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (hAckermannEstimate : 0 ≤ ackermannBound2) (hAckermannLe : ackermannBound2 ≤
        2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have hTwentyLeJ : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * ackermannBound2) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem gram_bound_scale_of_generic : GramBoundScaleOfGeneric := by
  intro level A d n W
  have hT := W.scaleHyp
  have hη := eta_of_scale_bounds hT.hLogLarge
  obtain ⟨𝒥, hJSpec2, -⟩ := hT.spanningFamily
  have hl : ∀ x ∈ W.sizeSet, 0 < x ∧
      PrimeCoordinates.upperWindow (etaOfScale W.scale) x ≤ ((ceilLogPow W.exponent3 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans log_pow_le_ceil⟩
  refine ⟨fun P hP σ _ _ α γ a k hNonzero ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := bounds_of_mem hP
    obtain ⟨hK, hζ⟩ := hJSpec2 P h₁ h₂
    have key := level hNonzero a ha k P (A.res P) (etaOfScale W.scale) W.sizeSet (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold ScaleFrameData.frameErrorBound
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.logScale := W.hLogLarge.htLarge.2.1
    have htJ : W.logScale ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.hLogLarge.hPowB
    obtain ⟨hκ, hJBound, -, hX⟩ := cutoff_sum_comparison W
    exact gram_budget_bounds (t := W.logScale) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (hJBound.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end ArithBounds
