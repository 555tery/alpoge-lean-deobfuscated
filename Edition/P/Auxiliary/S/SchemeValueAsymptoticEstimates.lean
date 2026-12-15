/- Reading edition
Develops limit comparisons with vanishing errors, estimates valuation growth for positive
scheme labels, and converts exponential sum bounds into additive inequalities.
-/

module

public import P.Auxiliary.S.SchemeSumTensorReduction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
open PartitionTensorValues
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

theorem is_standard_sum3 [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath BinaryIndex →
    Prop} {s : Scheme2 BinaryIndex ρ κ} {s' : Scheme2 BinaryIndex ρ' κ'}
    (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) : (s.sum2 s').IsStandard Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [Scheme2.sum2, Scheme2.glue2, hi]⟩

theorem positive_labels_of_standard_local [DecidableEq ρ] [Nonempty ρ] {s : Scheme2 BinaryIndex ρ κ} (hs :
    s.IsStandard (Local2 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_dyadic_scale_snd_zero : Tendsto (fun p : ℕ × ℕ => dyadicScale p.2) slope_one_ingredients (𝓝 0) := by
  have h1 : Tendsto dyadicScale atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (eventually_pos_and_level_ge j).mono fun _ h => h.2)

theorem tendsto_fst_nat_cast_at_top : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) slope_one_ingredients atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem limit_le_of_vanishing_errors {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ingredientsUltrafilter (𝓝 a))
    (hg : Tendsto g ingredientsUltrafilter (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in slope_one_ingredients, f p ≤ g p + K * dyadicScale p.2 + K' / p.1) : a ≤ b := by
  have hU : (ingredientsUltrafilter : Filter (ℕ × ℕ)) ≤ slope_one_ingredients := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_dyadic_scale_snd_zero.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_fst_nat_cast_at_top.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem limit_eq_of_eventually_eq {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ingredientsUltrafilter (𝓝 a)) (hg :
    Tendsto g ingredientsUltrafilter (𝓝 b))
    (h : ∀ᶠ p in slope_one_ingredients, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : BoundedValuationFamily F I E)

theorem g_univ_eq_G {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (SchemeVertex E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.labelRestriction, Φ.flatOfPos p hp, F.g_eq_half_support_integral, halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem exists_G_variance_bounds (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * dyadicScale p.2 :=
  (exists_halfPerimeter_bounds hE).imp fun _ h p hp => Φ.flatOfPos p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem exists_g_subset_variance_bound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (base_proof E) ≤ K * dyadicScale p.2 := by
  obtain ⟨n, e, he⟩ := exists_lp_isometry_of_opposite_pairs hE
  have : Nonempty (base_proof E) := ⟨⟨_, false_mem_nontrue_vertices⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.labelRestriction p _).trans (F.g_eq_half_support_integral _)).trans_le (half_support_nontrue_le hE p.2
        (he.nonneg2 _) he.le_last_of_mem)⟩

private theorem exp_normalized_term_le {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have hGPos3 : 0 < G := hL.trans_le hG
  have hbPos : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos hbPos, abs_of_pos hGPos3, div_le_one hGPos3]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hbPos)
    rw [div_le_iff₀' hGPos3]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have htSqLe : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left hGPos3.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) hbPos.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem additive_bound_of_exp_sum {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have hGPos3 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_normalized_term_le hL hG hK hb ht) (exp_normalized_term_le hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hGPos3.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end AuxiliaryTheory.PlanarValuation.SchemeValueInequalities
