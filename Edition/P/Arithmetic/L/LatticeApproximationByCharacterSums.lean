/- Reading edition
Uses character orthogonality and weighted sums of squared geometric series to approximate
arbitrary scaled real vectors by lattice points under a dual frequency exclusion
condition.
-/

module
public import P.Arithmetic.L.LatticeApproximationAndBasisStatements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

@[expose] public section

open Complex Finset
open scoped Real
open ArithmeticCore.UniformSelection.Core

namespace ArithmeticCore.UniformSelection.Assembly4

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
noncomputable def boxPoints (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Finset.Ico (0 : ℤ) U).filter (· ∈ Λ)

theorem mem_lattice_box_iff {v : ι → ℤ} :
    v ∈ boxPoints Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [boxPoints, Fintype.mem_piFinset]

def translateMod (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
theorem carryStep_eq (U : ℕ) (w v : ι → ℤ) :
    translateMod U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [translateMod, Int.emod_def]

theorem translate_mem_lattice_reps (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ} (hw : w ∈ Λ)
    (hWitness : v ∈ boxPoints Λ U) : translateMod U w v ∈ boxPoints Λ U := by
  rw [mem_lattice_box_iff] at hWitness ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [carryStep_eq]
  exact Λ.sub_mem (Λ.add_mem hWitness.2 hw) (hΛ _)

theorem translate_mod_neg_left_inverse {w v : ι → ℤ} (hWitness : v ∈ boxPoints Λ U) :
    translateMod U (-w) (translateMod U w v) = v := by
  rw [mem_lattice_box_iff] at hWitness
  funext i
  simp only [translateMod, Pi.neg_apply]
  rw [Int.emod_add_emod, add_neg_cancel_right, Int.emod_eq_of_lt (hWitness.1 i).1 (hWitness.1 i).2]

theorem translate_mod_neg_right_inverse {w v : ι → ℤ} (hWitness : v ∈ boxPoints Λ U) :
    translateMod U w (translateMod U (-w) v) = v := by
  rw [mem_lattice_box_iff] at hWitness
  funext i
  simp only [translateMod, Pi.neg_apply]
  rw [Int.emod_add_emod, neg_add_cancel_right, Int.emod_eq_of_lt (hWitness.1 i).1 (hWitness.1 i).2]

noncomputable def additiveChar (U : ℕ) (n : ℤ) : ℂ := Complex.exp (2 * π * I * n / U)

theorem character_add (U : ℕ) (a b : ℤ) : additiveChar U (a + b) = additiveChar U a * additiveChar U b := by
  simp only [additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem residue_sub_mul (hU : U ≠ 0) (a q : ℤ) : additiveChar U (a - U * q) = additiveChar U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [additiveChar, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, additiveChar]

theorem dvd_of_additive_char_eq_one (hU : U ≠ 0) {m : ℤ} (h : additiveChar U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    have := (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
    linear_combination this
  have h4 : m = n * U := by exact_mod_cast h3
  exact ⟨n, by rw [h4, mul_comm]⟩

theorem character_sum_eq_zero_of_not_dvd (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (μ w : ι → ℤ)
    (hw : w ∈ Λ) (hNotDvd20 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ boxPoints Λ U, additiveChar U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ boxPoints Λ U, additiveChar U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ boxPoints Λ U, additiveChar U (∑ i, μ i * translateMod U w v i) = S :=
    Finset.sum_nbij' (translateMod U w) (translateMod U (-w)) (fun v hWitness => translate_mem_lattice_reps hU hΛ hw hWitness)
      (fun v hWitness => translate_mem_lattice_reps hU hΛ (neg_mem hw) hWitness) (fun v hWitness => translate_mod_neg_left_inverse hWitness)
      (fun v hWitness => translate_mod_neg_right_inverse hWitness) (fun v _ => rfl)
  have hshift : S = additiveChar U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * translateMod U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [carryStep_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, residue_sub_mul hU.ne', character_add, mul_comm]
  have hWeightedSumNeOne : additiveChar U (∑ i, μ i * w i) ≠ 1 := fun h => hNotDvd20 (dvd_of_additive_char_eq_one hU.ne' h)
  have h0 : (1 - additiveChar U (∑ i, μ i * w i)) * S = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hWeightedSumNeOne))

noncomputable def periodPhase (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  Complex.exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

theorem prod_phase_zpow (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, periodPhase U c v i ^ μ i
      = additiveChar U (∑ i, μ i * v i) * Complex.exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [periodPhase, ← Complex.exp_int_mul, ← Complex.exp_sum, additiveChar, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_prod_exp_phase_zpow (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hLattice11 : IsBoxDense Λ U B) (c : ι → ℝ) (μ : ι → ℤ) (hμ : ∀ i, |μ i| ≤ B) :
    ∑ v ∈ boxPoints Λ U, ∏ i, periodPhase U c v i ^ μ i
      = if μ = 0 then ((boxPoints Λ U).card : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, μ i * w i := by
      by_contra hcon
      push Not at hcon
      exact h (hLattice11 μ hμ hcon)
    simp only [prod_phase_zpow, ← Finset.sum_mul, character_sum_eq_zero_of_not_dvd hU hΛ μ w hw hnd, zero_mul]

theorem lattice_character_sum_identity {α : Type} (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hLattice11 : IsBoxDense Λ U B) (c : ι → ℝ) (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ)
    (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ boxPoints Λ U, ∏ i, ∑ p ∈ T i, a i p * periodPhase U c v i ^ d p
      = (boxPoints Λ U).card * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  have h := sum_prod_exp_phase_zpow hU hΛ hLattice11 c (fun i => d (x i)) hx'
  rw [h, Finset.prod_ite_zero]
  have hiff : ((fun i => d (x i)) = 0) ↔ ∀ i ∈ Finset.univ, d (x i) = 0 := by
    simp [funext_iff]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

omit [Fintype ι] in
theorem conj_expPhase_eq_inv (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (periodPhase U c v i) = (periodPhase U c v i)⁻¹ := by
  rw [periodPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

omit [Fintype ι] in
theorem exp_phase_ne_zero (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : periodPhase U c v i ≠ 0 :=
  Complex.exp_ne_zero _

def pairDiff (p : ℕ × ℕ) : ℤ := p.1 - p.2

theorem indicator_mem_aux {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B) : |pairDiff p| ≤ B := by
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [pairDiff]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem star_eq_inv_pow {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ pairDiff p := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, pairDiff, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem sum_diff_eq_zero_indicator (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if pairDiff p = 0 then (1 : ℂ) else 0) = B := by
  rw [Finset.sum_product, Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
  · simp
  · intro k hk
    simp [pairDiff, sub_eq_zero, Finset.sum_ite_eq, hk]

def triangleVertices (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

def vertexCoeff (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

theorem abs_kernel_frequency_le {p : ℕ × ℕ} (hp : p ∈ triangleVertices B) :
    |pairDiff p| ≤ B := by
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [pairDiff]

theorem difference_kernel_expansion (hB : 0 < B) (w : ℂ) :
    ∑ p ∈ triangleVertices B, vertexCoeff p * w ^ pairDiff p = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [triangleVertices, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [vertexCoeff, pairDiff, hB.ne', zpow_neg, zpow_natCast, inv_pow]
  ring

theorem sum_zero_frequency_eq_two (hB : 0 < B) :
    (∑ p ∈ triangleVertices B, if pairDiff p = 0 then vertexCoeff p else 0) = 2 := by
  have h1 : ((0 : ℕ), (0 : ℕ)) ∉ ({(B, 0), (0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne]
  have h2 : ((B : ℕ), (0 : ℕ)) ∉ ({(0, B)} : Finset (ℕ × ℕ)) := by simp [hB.ne', hB.ne]
  rw [triangleVertices, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [vertexCoeff, pairDiff, hB.ne']

theorem normSq_geom_sum_mul {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ) = 2 - w ^ B - w⁻¹ ^ B := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    have := geom_sum_mul w B
    linear_combination -this
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← Complex.normSq_mul, h1, ← Complex.mul_conj, map_sub, map_one, map_pow, hw]
  linear_combination h2

theorem kernel_sum_bound (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (hLattice11 : IsBoxDense Λ U B)
    (c : ι → ℝ) :
    ∑ v ∈ boxPoints Λ U, ∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k)
      = (boxPoints Λ U).card * (B : ℝ) ^ Fintype.card ι := by
  have h := lattice_character_sum_identity hU hΛ hLattice11 c (fun _ => range B ×ˢ range B) (fun _ _ => (1 : ℂ))
    pairDiff (fun _ _ hp => indicator_mem_aux hp)
  simp only [one_mul] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod,
    star_eq_inv_pow (conj_expPhase_eq_inv U c _ _) (exp_phase_ne_zero U c _ _)]
  rw [h, sum_diff_eq_zero_indicator, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

theorem sum_box_char_eq (hU : 0 < U) (hB : 0 < B) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (hLattice11 : IsBoxDense Λ U B) (c : ι → ℝ) (j : ι) [DecidableEq ι] :
    ∑ v ∈ boxPoints Λ U,
        (∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) * normSq (1 - periodPhase U c v j)
      = (boxPoints Λ U).card * ∏ i, (if i = j then (2 : ℝ) else B) := by
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then triangleVertices B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then vertexCoeff p else 1
  have hd : ∀ i, ∀ p ∈ T i, |pairDiff p| ≤ B := by
    intro i p hp
    by_cases hij : i = j
    · simp only [T, hij, ↓reduceIte] at hp
      exact abs_kernel_frequency_le hp
    · simp only [T, hij, ↓reduceIte] at hp
      exact indicator_mem_aux hp
  have h := lattice_character_sum_identity hU hΛ hLattice11 c T a pairDiff hd
  have split : ∀ v, (∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) * normSq (1 - periodPhase U c v j)
      = ∏ i, (if i = j then normSq (∑ k ∈ range B, periodPhase U c v i ^ k) * normSq (1 - periodPhase U c v i)
          else normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) := by
    intro v
    have e : ∏ i, (if i = j then normSq (1 - periodPhase U c v i) else 1) = normSq (1 - periodPhase U c v j) := by
      simp
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have factor : ∀ v i, (((if i = j then normSq (∑ k ∈ range B, periodPhase U c v i ^ k) * normSq (1 - periodPhase U c v i)
          else normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) : ℝ) : ℂ)
        = ∑ p ∈ T i, a i p * periodPhase U c v i ^ pairDiff p := by
    intro v i
    by_cases hij : i = j
    · simp only [T, a, hij, ↓reduceIte]
      rw [normSq_geom_sum_mul (conj_expPhase_eq_inv U c _ _) (exp_phase_ne_zero U c _ _),
        difference_kernel_expansion hB]
    · simp only [T, a, hij, ↓reduceIte, one_mul]
      exact star_eq_inv_pow (conj_expPhase_eq_inv U c _ _) (exp_phase_ne_zero U c _ _) B
  apply Complex.ofReal_injective
  simp_rw [split]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, factor]
  rw [h, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · simp only [T, a, hij, ↓reduceIte]
    rw [sum_zero_frequency_eq_two hB]
    norm_num
  · simp only [T, a, hij, ↓reduceIte]
    rw [sum_diff_eq_zero_indicator]
    norm_num

theorem round_error_sq_le_chord_sq (t : ℝ) :
    16 * (t - round t) ^ 2 ≤ normSq (1 - Complex.exp (↑(2 * π * t) * I)) := by
  have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hnorm : normSq (1 - Complex.exp (↑(2 * π * t) * I)) = 2 - 2 * Real.cos (2 * π * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * t)
  have hcos : Real.cos (2 * π * t) = Real.cos (2 * π * (t - round t)) := by
    have e : 2 * π * t = 2 * π * (t - round t) + ((round t : ℤ) : ℝ) * (2 * π) := by ring
    rw [e, Real.cos_add_int_mul_two_pi]
  have hCosDouble : Real.cos (2 * π * (t - round t)) = 1 - 2 * Real.sin (π * (t - round t)) ^ 2 := by
    rw [show 2 * π * (t - round t) = 2 * (π * (t - round t)) by ring, Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (t - round t))
  have hsq : Real.sin (π * (t - round t)) ^ 2 = Real.sin (π * |t - round t|) ^ 2 := by
    rcases abs_choice (t - round t) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.sin_neg, neg_sq]
  have hSinLower : 2 * |t - round t| ≤ Real.sin (π * |t - round t|) := by
    have h1 := Real.mul_le_sin (x := π * |t - round t|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_nonneg (t - round t)])
    have h2 : 2 / π * (π * |t - round t|) = 2 * |t - round t| := by
      field_simp
    linarith
  have h0 : 0 ≤ 2 * |t - round t| := by positivity
  rw [hnorm, hcos, hCosDouble, hsq]
  nlinarith [mul_le_mul hSinLower hSinLower h0 (h0.trans hSinLower), sq_abs (t - round t)]

theorem exists_le_of_weighted_sum_le {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v) (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) :
    ∃ v ∈ s, f v ≤ t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v₀, hv₀, hPvPos⟩ : ∃ v ∈ s, 0 < P v := by
    by_contra h'
    push Not at h'
    exact absurd hpos (not_lt.mpr (Finset.sum_nonpos h'))
  have hlt : 0 < ∑ v ∈ s, P v * (f v - t) :=
    Finset.sum_pos' (fun v hWitness => mul_nonneg (hP v hWitness) (sub_pos.mpr (hcon v hWitness)).le)
      ⟨v₀, hv₀, mul_pos hPvPos (sub_pos.mpr (hcon v₀ hv₀))⟩
  have e : ∑ v ∈ s, P v * (f v - t) = ∑ v ∈ s, P v * f v - t * ∑ v ∈ s, P v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  linarith

theorem mul_prod_single_two [DecidableEq ι] (B : ℝ) (j : ι) :
    B * ∏ i, (if i = j then (2 : ℝ) else B) = 2 * B ^ Fintype.card ι := by
  have e1 : ∏ i, (if i = j then (2 : ℝ) else B) = 2 * ∏ i ∈ Finset.univ.erase j, B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then (2 : ℝ) else B) (Finset.mem_univ j)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have e2 : B ^ Fintype.card ι = B * ∏ i ∈ Finset.univ.erase j, B := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ => B) (Finset.mem_univ j), Finset.prod_const,
      Finset.card_univ]
  rw [e1, e2]
  ring

end ArithmeticCore.UniformSelection.Assembly4

theorem ArithmeticCore.UniformSelection.Assembly4.lattice_point_exists : ArithmeticCore.UniformSelection.Core.LatticeDualEstimate := by
  intro ι _ Λ U B hU hB hΛ hLattice11 c
  classical
  have hResidueBoxCardPos : 0 < (boxPoints Λ U).card :=
    Finset.card_pos.mpr ⟨0, mem_lattice_box_iff.mpr ⟨fun _ => ⟨le_rfl, by simp only [Pi.zero_apply]; exact_mod_cast hU⟩, Λ.zero_mem⟩⟩
  have hBRealPos : (0 : ℝ) < B := by exact_mod_cast hB
  have hURealPos : (0 : ℝ) < U := by exact_mod_cast hU
  have hA := kernel_sum_bound (ι := ι) (B := B) hU hΛ hLattice11 c
  have hWeightedBoxSum : ∑ v ∈ boxPoints Λ U, (∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) *
        ∑ j, normSq (1 - periodPhase U c v j)
      = ∑ j : ι, ((boxPoints Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_box_char_eq hU hB hΛ hLattice11 c j
  have hsum : ∑ v ∈ boxPoints Λ U, (∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k)) *
        ∑ j, normSq (1 - periodPhase U c v j)
      ≤ (2 * Fintype.card ι / B) *
        ∑ v ∈ boxPoints Λ U, ∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k) := by
    rw [hWeightedBoxSum, hA]
    have hmul : (B : ℝ) * ∑ j : ι, ((boxPoints Λ U).card : ℝ) * ∏ i, (if i = j then (2 : ℝ) else B)
        = 2 * Fintype.card ι * ((boxPoints Λ U).card * (B : ℝ) ^ Fintype.card ι) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl
        (g := fun _ => 2 * ((boxPoints Λ U).card : ℝ) * (B : ℝ) ^ Fintype.card ι)
        (fun j _ => by linear_combination ((boxPoints Λ U).card : ℝ) * mul_prod_single_two (B : ℝ) j)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff hBRealPos.ne']
    linarith [hmul]
  obtain ⟨v, hVMemBox, hWitness⟩ := exists_le_of_weighted_sum_le (boxPoints Λ U)
    (fun v => ∏ i, normSq (∑ k ∈ range B, periodPhase U c v i ^ k))
    (fun v => ∑ j, normSq (1 - periodPhase U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => Finset.prod_nonneg fun i _ => normSq_nonneg _)
    (by rw [hA]; exact mul_pos (by exact_mod_cast hResidueBoxCardPos) (pow_pos hBRealPos _)) hsum
  rw [mem_lattice_box_iff] at hVMemBox
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem hVMemBox.2 (hΛ _), fun i => ?_⟩
  have hle : normSq (1 - periodPhase U c v i) ≤ ∑ j, normSq (1 - periodPhase U c v j) :=
    Finset.single_le_sum (f := fun j => normSq (1 - periodPhase U c v j)) (fun j _ => normSq_nonneg _)
      (Finset.mem_univ i)
  have hRoundErrorSqLe : 16 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)) ^ 2 ≤ 2 * Fintype.card ι / B :=
    le_trans (round_error_sq_le_chord_sq ((v i : ℝ) / U - c i)) (hle.trans hWitness)
  have hCardDivBNonneg : (0 : ℝ) ≤ Fintype.card ι / B := by positivity
  have habs : |2 * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    have e : 2 * (Fintype.card ι : ℝ) / B = 2 * (Fintype.card ι / B) := by ring
    nlinarith
  rw [abs_mul, abs_two] at habs
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = |(U : ℝ) * ((v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i))| := by
        congr 1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ = U * |(v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)| := by
        rw [abs_mul, abs_of_pos hURealPos]
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        gcongr
        linarith
