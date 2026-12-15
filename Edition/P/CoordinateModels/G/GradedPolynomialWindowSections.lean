/- Reading edition
Uses binomial shift bounds to construct polynomial sections from vectors supported in a
finite grading window and identifies their evaluations with scaled diagonal actions.
-/

module

public import P.PrimeCoordinates.A.AffineGradingBinomialDefectBounds
public import P.PrimeCoordinates.F.FiltrationShiftBoundsForBinomialOperators
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.GradedThreePointLimits
open LocalModels FiniteRankModel MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M)

theorem diagonal_finset_sum_smul {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.subst_computed_inputs (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.subst_computed_inputs (c j) := G.ext_mul_proj fun i => by
  simp only [G.diagonal_mul_proj, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem diagonal_zero2 : G.subst_computed_inputs (fun _ => 0) = 0 := G.ext_mul_proj fun i => by rw [G.diagonal_mul_proj,
    zero_smul, zero_mul]

theorem diagonal_range_le_projection_range {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H =
    0) : endoRange (G.subst_computed_inputs c) ≤ endoRange (G.prob s) := by
  rw [endoRange_le_iff_mul_eq (G.setProj_idempotent s), IntegerGrading.prob, ← G.diagonal_mul2]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem diagonal_mem_upperTail {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.subst_computed_inputs c).1 v ∈
    toSubmodule2 (G.upperTail i) := by
  rw [G.upperTail_eq_range_setProj]
  exact diagonal_range_le_projection_range G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem diagonal_mem_lowerTail {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.subst_computed_inputs c).1 v ∈
    toSubmodule2 (G.lowerTail i) := by
  rw [G.lowerTail_eq_range_setProj]
  exact diagonal_range_le_projection_range G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem diagonal_eq_on_projection {s : Set ℤ} {v : M.W} (hWitness : (G.prob s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.subst_computed_inputs c).1 v = (G.subst_computed_inputs c').1 v := by
  have : G.subst_computed_inputs c * G.prob s = G.subst_computed_inputs c' * G.prob s := by
    rw [IntegerGrading.prob, ← G.diagonal_mul2, ← G.diagonal_mul2]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.subst_computed_inputs c).1 ((G.prob s).1 v) = (G.subst_computed_inputs c').1 ((G.prob s).1 v) at this
  rwa [hWitness] at this

theorem neg_choose_succ_eq_add (b : ℤ) (n : ℕ) :
    binomialSequence K (-1) (b + 1) (n + 1) = binomialSequence K (-1) b n + binomialSequence K (-1) b (n + 1) := by
  funext i
  simp only [binomialSequence, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem binomial_shiftBound_of_neg_one {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n))) (R n : ℕ) :
        HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact neg_choose_shift_bound G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [affine_choose_zero, G.diagonal_one2]; exact HasShiftBound.one2
    | succ n =>
      rw [Nat.cast_succ, neg_choose_succ_eq_add, G.diagonal_add2]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def affineLineGrading : M.F := G.filtration.translate2 (-(1 / 2))
def oppositeAffineGrading : M.F := G.w'.translate2 (1 / 2)

theorem affineLineGrading_step (a : ℝ) : (affineLineGrading G).step a = G.upperTail ⌈a⌉ := by
  rw [affineLineGrading, Filtration2.step_translate, G.filtration_step2]
  congr 2
  ring

theorem oppositeAffineGrading_step (a : ℝ) : (oppositeAffineGrading G).step a = G.lowerTail (1 - ⌈a⌉) := by
  rw [oppositeAffineGrading, Filtration2.step_translate, G.oppositeFiltration_step, show a - 1 / 2 - 1 / 2 =
      a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem affine_firstMoments_add_eq_zero : (affineLineGrading G).mean2 + (oppositeAffineGrading G).mean2 = 0 := by
  rw [affineLineGrading, oppositeAffineGrading, Filtration2.degree_translate, Filtration2.degree_translate,
      G.isOpposite_filtrations.mean2]
  ring

theorem shifted_steps_isCompl (R : ℕ) (m : ℤ) : IsCompl ((normalizeTrunc R (affineLineGrading G)).step m)
    ((normalizeTrunc R (oppositeAffineGrading G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, normalize_trunc_step, normalize_trunc_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), affineLineGrading_step,
      oppositeAffineGrading_step,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isCompl_step_of_no_atom m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def component2 (b : M.F) (R : ℕ) : FiltrationConfiguration M :=
  ⟨normalizeTrunc R (affineLineGrading G), normalizeTrunc R (oppositeAffineGrading G), normalizeTrunc R b, R,
      boundedBy_rounded_truncation _ _, boundedBy_rounded_truncation _ _, boundedBy_rounded_truncation _ _,
    shifted_steps_isCompl G R⟩

theorem coefficientSpace_le_sections (T : FiltrationConfiguration M) (e : ℕ) : coefficientSpace T.A T.A' T.P e T.R ≤
    T.exists_geometric_base_change.product_le_sections e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := mem_coefficientSpace_iff.1 hf
  refine FiniteRankModel.mem_iInf_of_finite.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (mem_sigmaTensor_iff _ _).2 fun j => (h₀ j).1, ?_⟩
    change act2 M.W (symPowMatrix 1 e) f = f
    rw [symPowMatrix_one, arithmeticAction_one_apply]
  · refine ⟨fun j => f j.rev, (mem_sigmaTensor_iff _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (FiltrationConfiguration.symPow_swap_action_eq_rev e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨act2 M.W (binomialMatrix K e) f, (mem_sigmaTensor_iff _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [FiltrationConfiguration.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change act2 M.W (symPowMatrix (FiltrationConfiguration.threeBranchMatrices K 2) e) _ = f
      rw [arithmeticAction_comp_apply, mul_eq_one_comm.1 (FiltrationConfiguration.binomialMatrix_mul_symPow_sub_one e),
          arithmeticAction_one_apply]

def right_base_of_compatible_forms (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem windowPolynomial_of_mem (h : H ∈ Set.Icc (-R : ℤ) R) : right_base_of_compatible_forms K R m H =
    (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem window_coeff_zero_of_low_grade {i : ℕ} (h : H < R - i) : (right_base_of_compatible_forms K R m H).coeff i = 0 := by
  rw [right_base_of_compatible_forms]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem window_coeff_zero_of_high_grade {i : ℕ} (h : (R + m : ℤ) - i < H) : (right_base_of_compatible_forms K R m H).coeff i = 0 := by
  rw [right_base_of_compatible_forms]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem windowPolynomial_degree_lt : (right_base_of_compatible_forms K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact window_coeff_zero_of_high_grade (by have := hH.1; omega)
  · rw [right_base_of_compatible_forms, ite_eq_right hH, coeff_zero]

theorem windowPolynomial_taylor_coeff (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (right_base_of_compatible_forms K R m H)).coeff j =
    if m ≤ j then binomialSequence K (-1) R (j - m) H else 0 := by
  rw [windowPolynomial_of_mem h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, binomialSequence,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem windowPolynomial_eval (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (right_base_of_compatible_forms K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [windowPolynomial_of_mem h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def filteredWindow (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.subst_computed_inputs fun H =>
    (right_base_of_compatible_forms K R m H).coeff i).1 v

theorem filteredWindow_linear_coeff_sum (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • filteredWindow G R m v i =
      (G.subst_computed_inputs fun H => (T (right_base_of_compatible_forms K R m H)).coeff r).1 v := by
  simp only [← PolynomialAction.sum_coeff_mul_eq_coeff_apply T windowPolynomial_degree_lt r]
  rw [diagonal_finset_sum_smul]
  simp [filteredWindow]

variable {b : M.F} {v : M.W}

theorem filteredWindow_mem_coefficientSpace (low : ∀ n, HasShiftBound (fun l : ℤ =>
    b.step l) n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)))
    (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ toSubmodule2 (b.step (R - m : ℤ))) :
    filteredWindow G R m v ∈ (coefficientSpace (component2 G b R).A (component2 G b R).A' (component2 G b R).P (2 * R + m + 1) R).1 := by
  refine mem_coefficientSpace_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine toSubmodule_mono ?_ (diagonal_mem_upperTail G (i := R - (i : ℕ)) (fun H => window_coeff_zero_of_low_grade) v)
    have := step_le_normalizeTrunc (R := R) (affineLineGrading G) (m := R - (i : ℕ)) (by omega)
    rwa [affineLineGrading_step, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine toSubmodule_mono ?_ (diagonal_mem_lowerTail G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => window_coeff_zero_of_high_grade (by have := i.2; omega)) v)
    have := step_le_normalizeTrunc (R := R) (oppositeAffineGrading G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [oppositeAffineGrading_step, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have hTaylorCoeff := filteredWindow_linear_coeff_sum G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at hTaylorCoeff
    rw [co, hTaylorCoeff, diagonal_eq_on_projection G hWitness fun H hH => windowPolynomial_taylor_coeff hH j]
    refine toSubmodule_mono (step_le_normalizeTrunc b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := binomial_shiftBound_of_neg_one G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [diagonal_zero2]
      exact zero_mem _

theorem eval_filteredWindow (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    act2 M.W (evalRow (t, 1) _) (filteredWindow G R m v) () = ((t - 1) ^ m * t ^ R) • (G.subst_computed_inputs fun H => t⁻¹ ^ H).1 v := by
  have := filteredWindow_linear_coeff_sum G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [arithmeticAction_apply, evalRow, one_pow, mul_one]
  rw [this, diagonal_eq_on_projection G hWitness (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => windowPolynomial_eval hH ht,
    G.diagonal_smul2]
  rfl

theorem diagonal_mem_genericFiber_step [Infinite K] (low : ∀ n, HasShiftBound (fun l : ℤ =>
    b.step l) n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)))
    (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ toSubmodule2 (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.subst_computed_inputs fun H => t⁻¹ ^ H).1 v ∈ toSubmodule2
        (((component2 G b R).exists_geometric_base_change.supportFiltration.eval2 (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (component2 G b R).exists_geometric_base_change.IsAdapted (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data2.ratio_scalar_descends, FiltrationConfiguration.exists_geometric_base_change,
        FiltrationConfiguration.threeBranchMatrices, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (component2 G b R).exists_geometric_base_change.stepIndex (R - m : ℤ) = 2 * R + m + 1 := by
    rw [Data2.stepIndex, FiltrationConfiguration.totalRadius_eq_three_mul, Int.ceil_intCast, show (component2 G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data2.supportFiltration_eval_of_adapted _ off, Data2.eval_step_eq_map _ off, idx, ← Submodule.smul_mem_iff _ unit,
      ← eval_filteredWindow G hWitness h₀]
  exact ⟨_, coefficientSpace_le_sections (component2 G b R) _ (filteredWindow_mem_coefficientSpace G low hWitness hb), rfl⟩

end AuxiliaryTheory.CoordinateModels.GradedThreePointLimits
