/- Reading edition
Combines superadditivity of Gram pairings with sheared point combinations to bound
pairings below by the bilinear form. Also bounds norms of patch-weighted combinations by
total weight, scale count and upper scale.
-/

module

public import P.Auxiliary.P.PointCombinationsAndPairStepBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ :
    Finset ℝ} (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω δ => E δ ω)
include hE

theorem gram_comb_add_sum_le {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    MetricCone.pairing2 h (𝒥.comb E b) + ∑ x ∈ S, MetricCone.pairing2 h (𝒥.comb E (P x)) ≤
      MetricCone.pairing2 h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.weightedGeneratorSum_add E (P x) _ hE]
    linarith [inner_box_left_of_compatible h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem card_mul_triple_le_gram_combine (hNonzero : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, importedHeightGapProof α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * tripleForm η b w ≤ MetricCone.pairing2 (pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s)
        (𝒥.comb (joinedRays E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (joinedRays E α γ t) b = 𝒥.comb E b := fun t =>
    comb_shear_of_tail_le hE hNonzero 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (sum_gram_le_point_combine T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, gram_comb_eq_triple_form 𝒥 (nondegenerate_shear hE hNonzero v), triple_form_comm]

theorem decomposed_pair_estimate (hNonzero : α ≠ γ) (hK : 𝒥.SatisfiesFiberIdentity) (hη : 0 < η) (eta_le_one_div_fifty :
    η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, importedHeightGapProof α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s
    T.card * tripleForm η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p) ≤
      MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2
  have parts : ∀ x, T.card * tripleForm η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * dyadicScale η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p ≤ MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hEraseSumEq : ∀ l m, importedHeightGapProof α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [tail_diff_add, hb, tail_diff_finset_sum, P, tail_diff_smul, tail_diff_pair_weight hNonzero, zero_add]
    have := pair_step_lower_bound 𝒥 hE hNonzero hK hη eta_le_one_div_fifty x.1 x.2 (hl _ x.1.2) (hc x.2)
        (fun l m => by rw [hEraseSumEq]; positivity)
      (by
        rw [hEraseSumEq]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : tripleForm η w w = tripleForm η b w + ∑ x, tripleForm η (P x) w := by
    nth_rw 1 [hw]
    rw [triple_form_add_left, triple_form_finset_sum_left]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * dyadicScale η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have hSumSpec := gram_comb_add_sum_le 𝒥 (nondegenerate_shear hE hNonzero s) Finset.univ b P h
  rw [← hw] at hSumSpec
  have := card_mul_triple_le_gram_combine 𝒥 hE hNonzero hb w T s
  rw [norm, mul_add]
  linarith

theorem norm_comb_patch_le (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : MetricCone.norm2 (𝒥.comb E (patchState η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (norm_comb_le_total_weight 𝒥 hE (log_nonneg2 hη eta_le_one_div_fifty) (variance_le_one hη eta_le_one_div_fifty) _).trans ?_
  gcongr
  have exists_bounded_tagged_contractions : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_upper hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left exists_bounded_tagged_contractions (by positivity))
  simp only [Fintype.sum_prod_type, patchState, NNReal.coe_mul, coe_to_nnreal_lo eta_le_one_div_fifty fun x hx =>
      (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_mul_bound_nonneg (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (lo_pos eta_le_one_div_fifty (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_upper hη (hl x hx).1).trans (hl x hx).2

theorem combined_error_le_geometric {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (hMulNonneg4 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
