/- Reading edition
Extends a valuation increment bound to lattice distances and uses weighted chains to
control filtration pairings and recover bounds on filtration steps.
-/

module

public import P.PrimeCoordinates.B.BoundedFiltrationIntegralEstimates

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2 ValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

structure ValuationLipschitz (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem IsBoundedBy.jetGramDiff {z : Filtration2 L} {R : ℝ} (hz : IsBoundedBy z R) (hR : 0 ≤ R) :
    ValuationLipschitz R fun V => pairing2 z (indicator2 V) where
  bot := by simp [hz.inner_indicator_add_eq_step_sum hR, CompleteValuedLattice.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (intervalIntegrable_val_step_inf z W (-R) R).sub (intervalIntegrable_val_step_inf z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (ValuedLattice.val_mono (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => val_inf_sub_le_of_le (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (intervalIntegrable_val_step_inf z W _ _)
      (intervalIntegrable_val_step_inf z V _ _)] at h₁ h₂
    rw [hz.inner_indicator_add_eq_step_sum hR, hz.inner_indicator_add_eq_step_sum hR, abs_le]
    constructor <;> linarith

namespace ValuationLipschitz
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_le_mul_dist (hg : ValuationLipschitz R g) (V W : L) : |g V - g W| ≤ R * dist2 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [dist_eq_val_sub_two_inf, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def meetValDefect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem defect_mono_below (hg : ValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    meetValDefect R g V S ≤ meetValDefect R g V T := by
  rw [meetValDefect, meetValDefect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem defect_antitone_above (hg : ValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    meetValDefect R g V T ≤ meetValDefect R g V S := by
  rw [meetValDefect, meetValDefect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem defect_bot (hg : ValuationLipschitz R g) (V : L) : meetValDefect R g V ⊥ = 0 := by
  simp [meetValDefect, hg.bot, CompleteValuedLattice.val_bot]

private theorem exists_weighted_chain_defect_bound (hg : ValuationLipschitz R g) {n : ℕ} {S : Fin n →
    L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * meetValDefect R g V ⊤ ≤ ∑ i, w i * meetValDefect R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, hKMinimal⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => hKMinimal m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ meetValDefect R g (S k) (S i) := fun i hi =>
      (hg.defect_bot (S k)).ge.trans (hg.defect_mono_below bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → meetValDefect R g (S k) ⊤ ≤ meetValDefect R g (S k) (S i) := fun i hi =>
      hg.defect_antitone_above le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * meetValDefect R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * meetValDefect R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : meetValDefect R g ⊥ ⊤ ≤ 0 := (hg.defect_antitone_above le_top le_rfl).trans (hg.defect_bot ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.defect_antitone_above le_top bot_le) (w i).coe_nonneg

theorem bound (hg : ValuationLipschitz R g) (hR : 0 ≤ R) (hm : mass2 L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Filtration2 L) (hx : ∀ z, pairing2 z x = ∑ i, w i * pairing2 z (indicator2 (S i)) - c * z.mean2) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * norm2 x := by
  obtain ⟨V, hV⟩ := hg.exists_weighted_chain_defect_bound hS w c
  have hAbsEvalLeNorm : ∀ U : L, |pairing2 (indicator2 U) x| ≤ norm2 x := fun U => by
    refine (abs_inner_le_norm_mul_norm _ _).trans (mul_le_of_le_one_left (normOf_nonneg x) ?_)
    rw [← sq_le_one_iff₀ (normOf_nonneg _), norm_indicator_sq, ← hm]
    exact val_le_total U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (hAbsEvalLeNorm V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (hAbsEvalLeNorm ⊤)).1 hR
  simp only [hx, inner_indicator_indicator, degree_indicator, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [meetValDefect, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem bounded_of_step_gram_bounds (hg : ValuationLipschitz R g) {h : Filtration2 L} (htop : g ⊤ ≤ pairing2 (indicator2 ⊤) h)
    (hStepDistLe : ∀ a, pairing2 (indicator2 (h.step a)) h ≤ g (h.step a)) : IsBoundedBy h R := by
  refine ⟨?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos2 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CompleteValuedLattice.eq_top_of_mass_le_val ?_).ge
    have h₁ := gram_top_sub_gram_step_le h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (mass2 L - val (h.step a)) := by
      rw [mass2] at *
      linarith [hStepDistLe a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := mul_val_step_le_gram_indicator h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteValuedLattice.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [hStepDistLe a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end ValuationLipschitz

end AuxiliaryTheory.PrimeCoordinates
