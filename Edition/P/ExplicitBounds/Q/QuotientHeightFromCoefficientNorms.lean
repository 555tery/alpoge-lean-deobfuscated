/- Reading edition
Bounds the logarithmic height of a quotient of evaluated integer polynomials using
coefficient norms, homogenization, and the sum of coordinate heights.
-/

import P.ExplicitBounds.F.ForwardStepEstimateStatements
import P.ExplicitBounds.H.HomogenizationAndIntegerHeightBounds
import P.ExplicitBounds.T.TupleHeightFromCoordinateHeights

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels ProjectiveEstimates.IntegerPolynomialHeights
    _root_.StatementData
  NumberField Height MvPolynomial Module

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℝ := ∑ t ∈ P.support, |(P.coeff t : ℝ)|

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) : coeffNorm P = ∑ t ∈ S, |(P.coeff t : ℝ)| := by
  refine Finset.sum_subset hS fun t _ ht => ?_
  rw [MvPolynomial.notMem_support_iff.mp ht]
  simp

private theorem coeff_norm_add_le {σ : Type} [DecidableEq σ] (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  set S := P.support ∪ Q.support
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) (support_add), coeff_norm_eq_sum_of_support_subset P Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [show (P + Q).coeff t = P.coeff t + Q.coeff t by simp, Int.cast_add]
  exact abs_add_le _ _

private theorem coeff_norm_sum_le {σ α : Type} [DecidableEq σ] (S : Finset α)
    (f : α → MvPolynomial σ ℤ) :
    coeffNorm (∑ s ∈ S, f s) ≤ ∑ s ∈ S, coeffNorm (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs]
    exact (coeff_norm_add_le _ _).trans (by linarith)

private theorem coeff_norm_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm (monomial m c) = |(c : ℝ)| := by
  classical
  by_cases hc : c = 0
  · simp [coeffNorm, hc]
  · simp [coeffNorm, support_monomial, hc, coeff_monomial]

private theorem coeff_norm_homogenize_le {σ : Type} (D : ℕ) (b : MvPolynomial σ ℤ) :
    coeffNorm (IntegerPolynomialHeights.homogenizeToDegree5 D b) ≤ coeffNorm b := by
  classical
  refine (coeff_norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [rename_monomial, monomial_mul_monomial, mul_one, coeff_norm_monomial]

private theorem log_height_le_sum_log_height_one {F ι : Type} [Field F] [NumberField F] [Fintype ι] (y : ι → F) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  set e := Fintype.equivFin ι
  rw [← logHeight_comp_equiv e.symm y]
  refine (HeightEstimates5.EffectiveMixedShimuraModelForm.logHeight_le_sum_logHeightOne (y ∘ e.symm)).trans (le_of_eq ?_)
  exact Equiv.sum_comp e.symm fun i => logHeight₁ (y i)

private theorem log_height_le_of_bounded_eval_quotient {F ι : Type} [Field F] [NumberField F] [Fintype ι] {g : ℕ}
    (w : ι → F) {x : F}
    {p q : MvPolynomial ι ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) (hDenomNeZero3 : aeval w q ≠ 0)
    (hx : aeval w q * x = aeval w p) :
    logHeight₁ x ≤ finrank ℚ F * (g * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
  classical
  set h : Fin 2 → MvPolynomial (Option ι) ℤ := fun j => IntegerPolynomialHeights.homogenizeToDegree5 g (![p, q] j)
  have hb : ∀ j, Bounded2 g (![p, q] j) := by
    intro j
    fin_cases j
    exacts [hp, hq]
  have hH : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := fun j =>
    (IntegerPolynomialHeights.homogenize_is_homogeneous3 fun s hs => (le_totalDegree hs).trans (hb j).1).map _
  have key := logHeight_eval_le hH (fun o : Option ι => o.elim 1 w)
  have hEvalEq : (fun j => eval (fun o : Option ι => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w p, aeval w q] := by
    funext j
    rw [eval_map, IntegerPolynomialHeights.eval_homogenize_at_one]
    fin_cases j <;> simp [aeval_def]
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ (2 : ℝ) ^ g := by
    intro j
    refine (coeff_norm_homogenize_le g _).trans ?_
    have h2 : ((∑ t ∈ (![p, q] j).support, ((![p, q] j).coeff t).natAbs : ℕ) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (hb j).2
    refine le_of_eq_of_le ?_ h2
    unfold coeffNorm
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    rfl
  have hB := IntegerPolynomialHeights.mul_height_bound_le_coeff_sum_pow (F := F) h (one_le_pow₀
      (by norm_num : (1 : ℝ) ≤ 2)) hsum
  have hLogBound : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = _ := by rw [Real.log_pow, Real.log_pow]
  have hy : logHeight (fun o : Option ι => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
    refine (log_height_le_sum_log_height_one _).trans (le_of_eq ?_)
    rw [Fintype.sum_option]
    simp [logHeight₁_one]
  have hxq : x = aeval w p / aeval w q := by rw [eq_div_iff hDenomNeZero3, mul_comm, hx]
  rw [hEvalEq] at key
  rw [hxq, logHeight₁_div_eq_logHeight]
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

private theorem le_growth_bound (a b : ℕ) : b ≤ baseGrowth a b :=
  (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

theorem quotient_height_after_forward_step : QuotientHeightAfterForwardStep := by
  intro a G G' hs g F ι _ _ _ w x ⟨p, q, hp, hq, hDenomNeZero3, hx⟩
  have hIdLe : ∀ b, id b ≤ G b := fun b => (le_growth_bound a b).trans (hs.1.2 b)
  have hGLe : (g : ℝ) ≤ G' g := by
    exact_mod_cast (Function.id_le_iterate_of_id_le hIdLe 9 g).trans (hs.2 g)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have key := log_height_le_of_bounded_eval_quotient w hp hq hDenomNeZero3 hx
  have hsum : ∑ l, logHeight₁ (w l) = finrank ℚ F * ∑ l, ht (w l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold ht
    field_simp
  have hH : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => by
    unfold ht
    exact div_nonneg (zero_le_logHeight₁ _) hd.le
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : (finrank ℚ F : ℝ) * (g * Real.log 2) ≤ finrank ℚ F * g :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg hLogTwoLeOne) hd.le
  have h2 : (g : ℝ) * ((1 + ∑ l, ht (w l)) * finrank ℚ F) ≤
      G' g * ((1 + ∑ l, ht (w l)) * finrank ℚ F) :=
    mul_le_mul_of_nonneg_right hGLe (by positivity)
  rw [hsum] at key
  rw [show ht x = logHeight₁ x / finrank ℚ F from rfl, div_le_iff₀ hd]
  nlinarith

end ArithBounds.ProjectiveEstimates.WittBounds
