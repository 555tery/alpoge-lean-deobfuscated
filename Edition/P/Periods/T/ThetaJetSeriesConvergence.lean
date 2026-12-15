/- Reading edition
Bounds individual theta series terms by Gaussian decay uniformly near a period matrix,
proving absolute summability of the jet series, identifying the zeroth jet with the theta
function, and computing lattice translation behaviour.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def characteristicShift (a : V ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : V ν) (l : ν → ℤ) : ℂ :=
  ex (characteristicShift a l ⬝ᵥ Ω *ᵥ characteristicShift a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2)

omit [DecidableEq ν] in
theorem jet_eq_truncatedFamily_split (a : V ν) (j : Option ν) : jets Ω a j = ∑' l, j.elim 1 (characteristicShift a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_term_eq2 (a : V ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i => (l i : ℝ) + a.1 i))) := by
  have e : characteristicShift a l = hcLe2 fun i => (l i : ℝ) + a.1 i := by funext i; simp [characteristicShift, hcLe2]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = hcLe2 fun i => 2 * (l i : ℝ) + a.1 i := by funext i; simp [hcLe2]
  rw [term, norm_ex, e, e', complexify_dotProduct, add_im, ofReal_im, add_zero, im_complexify_dotProduct, im_mulVec_complexify]

omit [DecidableEq ν] in
theorem term_bound_near_period (h : (Ω.map im).PosDef) (a : V ν) (R : ℝ) : ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := exists_posDef_l1_lower_bound h
  refine ⟨c / 2, by positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_term_eq2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine abs_dotProduct_le _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dotProduct_le _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have hPiMulBound := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have hMulLeAbsMul := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem monomial_growth_bound (a : V ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (characteristicShift a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖characteristicShift a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ, add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_monomial_mul_term (h : (Ω.map im).PosDef) (a : V ν) (m : List ν) :
    Summable fun l => ‖(m.map (characteristicShift a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := monomial_growth_bound a m
  obtain ⟨ε, ε0, K', hK'⟩ := term_bound_near_period h a m.length
  refine (summable_exp_neg_abs.mul_left (|K| * K')).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summable_jet_term (h : (Ω.map im).PosDef) (a : V ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (characteristicShift a l) * term Ω a l‖ := by
  simpa using summable_monomial_mul_term h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem jets_none_eq_theta (h : Ω.IsSymm) (a : V ν) : jets Ω a none = thetaChar Ω a := by
  rw [jet_eq_truncatedFamily_split, thetaChar, doubleLowerThreshold, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : characteristicShift a l = (fun i => (l i : ℂ)) + hcLe2 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i => (l i : ℂ)) + hcLe2 a.1 := by
    funext i; simp [hcLe2, two_mul]
  rw [Option.elim_none, one_mul, term, ← ex_add2, e, e']
  simp only [remaining_condition, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_symm h (hcLe2 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem trivialAbelianVariety_eq_translate (h : Ω.IsSymm) (N : ℕ) (a : V ν) (b : LayeredIndex ν N) : trivialAbelianVariety N Ω a b = translateWitt 1 (point2 b) (thetaChar Ω) a := by
  simp [trivialAbelianVariety, eventual_base_mem, translateWitt, jets_none_eq_theta h]

omit [DecidableEq ν] in
theorem jets_translate_lattice (a : V ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    jets Ω (a + localShiftPoint l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) * jets Ω a j := by
  rw [jet_eq_truncatedFamily_split, jet_eq_truncatedFamily_split, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (characteristicShift a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : characteristicShift (a + localShiftPoint l) n = characteristicShift a (n + l.1) := by
    funext i; simp [characteristicShift, localShiftPoint]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + localShiftPoint l).1 i) ⬝ᵥ hcLe2 (a + localShiftPoint l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, hcLe2, localShiftPoint, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add2, ← add_assoc, ex_add2 _ (2 * _),
    ex_two_mul_int, mul_one, add_left_comm]

end PeriodLatticeRealization
