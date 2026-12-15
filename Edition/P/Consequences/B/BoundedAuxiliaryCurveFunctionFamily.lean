/- Reading edition
Bounds polynomial combinations divided by linear denominators and uses these estimates to
construct a finite family of curve functions with controlled cardinality, degrees and
heights.
-/

module
public import P.Consequences.S.SpecializationPipelineStatements
import P.Consequences.P.PolynomialCombinationRepresentationBounds
import P.Consequences.H.HeightsOfLatticeEvaluationConstants

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField StatementData Finset
open PolynomialCombinationBounds

section Main
variable {F : Type} [Field F] [NumberField F]

private theorem height_bound_le_shifted_pow_mul {g : ℕ} (hg : 1 ≤ g) {H : ℝ} (hH : 0 ≤ H) :
    evaluationConstantHeightBound g H ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := by
  unfold evaluationConstantHeightBound
  have hLogTwo3 := log_two_le_decimal_bound
  rcases Nat.lt_or_ge g 3 with h | h
  · interval_cases g
    · have h4 : Real.log (2 * ((1 : ℕ) : ℝ) + 2) = 2 * Real.log 2 := by
        rw [show (2 * ((1 : ℕ) : ℝ) + 2) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      norm_num
      nlinarith
    · have h6 : Real.log (2 * ((2 : ℕ) : ℝ) + 2) ≤ 3 * Real.log 2 := by
        rw [← Real.log_rpow (by norm_num)]
        exact Real.log_le_log (by norm_num) (by norm_num)
      norm_num at h6 ⊢
      nlinarith
  · have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast h
    have hL : Real.log (2 * (g : ℝ) + 2) ≤ 2 * g + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g + 2 by linarith)
      linarith
    have hLBound : 0 ≤ Real.log (2 * (g : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hPowBound8 : ((g : ℝ) + 2) ^ 5 ≤ ((g : ℝ) + 2) ^ (g + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hA : (2 * (g : ℝ) ^ 3 + 2 * g ^ 2 + 2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hB : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) ≤ ((g : ℝ) + 2) ^ 5 := by
      nlinarith [pow_pos (show (0 : ℝ) < g by linarith) 5, pow_pos (show (0 : ℝ) < g by linarith) 4,
        pow_pos (show (0 : ℝ) < g by linarith) 3]
    have hC : (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * Real.log (2 * g + 2) ≤
        (2 * (g : ℝ) ^ 3 + g ^ 2 + 2 * g + 3) * (2 * g + 1) := by gcongr
    have hpos : (0 : ℝ) ≤ ((g : ℝ) + 2) ^ 5 := by positivity
    nlinarith

private theorem ht_coeff_C_le (c : F) (j : ℕ) : ht ((C c : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C]
  split_ifs
  · exact le_rfl
  · simp [ht_nonneg]

private theorem height_coeff_C_mul_X_pow_le (c : F) (k j : ℕ) :
    ht ((C c * X ^ k : F[X]).coeff j) ≤ ht c := by
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact le_rfl
  · simp [ht_nonneg]

private theorem height_coeff_X_pow_le_zero (k j : ℕ) : ht ((X ^ k : F[X]).coeff j) ≤ 0 := by
  rw [coeff_X_pow]
  split_ifs <;> simp

private theorem height_coeff_X_sub_C_le (v : F) (j : ℕ) : ht ((X - C v : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [ht_nonneg]

private theorem height_coeff_C_sub_X_le (v : F) (j : ℕ) : ht ((C v - X : F[X]).coeff j) ≤ ht v := by
  rw [coeff_sub, coeff_X, coeff_C]
  rcases j with _ | _ | j <;> simp [ht_nonneg]

private theorem ht_natCast_le_log_succ {e g : ℕ} (he : e ≤ g) : ht (e : F) ≤ Real.log (g + 1) := by
  have h := ht_intCast2 (F := F) (e : ℤ)
  push_cast at h
  rw [h]
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by positivity)]
  have : (e : ℝ) ≤ g := by exact_mod_cast he
  apply max_le <;> linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]

end Main

section Cases
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem degreeCompatible_sum_div_linear {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) {ι : Type} [Fintype ι]
    {t y : K} (hStepError : Transcendental F t) {g : ℕ} (hg2 : 2 ≤ g) (hc : Fintype.card ι ≤ g)
    {H Hc : ℝ} (hH : 0 ≤ H) (hHeightNonneg16 : 0 ≤ Hc)
    (hHcBound2 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1))
    (f : ι → K) (hf : ∀ l, DegreeCompatible F t y g H (f l)) (P : ι → F[X]) (hP : ∀ l, (P l).natDegree ≤ g)
    (hPSpec : ∀ l j, ht ((P l).coeff j) ≤ Hc) (E : F[X]) (hENonneg : E ≠ 0) (hE : E.natDegree ≤ 1)
    (hApprox3 : ∀ j, ht (E.coeff j) ≤ Hc) :
    DegreeCompatible F t y (G g) (G g * (1 + H)) ((∑ l, aeval t (P l) * f l) / aeval t E) := by
  classical
  have hgGrowth : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hGrowthReal : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast hgGrowth
  refine degree_compatible_mono (degree_compatible_poly_sum_div_linear hStepError (by omega) hH hHeightNonneg16
      f hf P hP hPSpec E hENonneg hE hApprox3) ?_ ?_
  · calc (Fintype.card ι + 2) * g + 1 ≤ (g + 2) * g + 1 := by gcongr
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hgGrowth
  · calc _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := height_constant_le_pow hg2 hc hH hHeightNonneg16 hHcBound2
      _ ≤ G g * (1 + H) := by gcongr

variable {G : ℕ → ℕ} {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H : ℝ}
  {q : 𝓑.Index2 → points2 F K}

private theorem height_le_coefficient_bound (hg : 1 ≤ g) (hH : 0 ≤ H) :
    H ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
  have : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hLBound : 0 ≤ Real.log ((g : ℝ) + 1) := Real.log_nonneg (by linarith)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) this 3]

private theorem degreeCompatible_differential_coeff (hG : ArithmeticCore.V.Vojta.Good G) (hS :
    BoundedSmoothModel 𝓑 P₀ y g H) (hg2 : 2 ≤ g)
    (a : 𝓑.Index2) :
    DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (𝓑.s a) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hk : (a.2 : ℕ) ≤ g := by
    have := a.2.isLt
    have := hS.hSuccDegreeLePow a.1
    omega
  have key := degreeCompatible_sum_div_linear hG (ι := Unit) 𝓑.transcendental hg2 (by simp; omega) hH le_rfl
    (le_trans hH (height_le_coefficient_bound (by omega) hH)) (fun _ => 𝓑.dual a.1)
    (fun _ => (hS.basis a.1).2)
    (fun _ => X ^ (a.2 : ℕ)) (fun _ => (natDegree_X_pow_le _).trans hk)
    (fun _ j => height_coeff_X_pow_le_zero _ j) 1 one_ne_zero (by simp)
    (fun j => by rw [coeff_one]; split_ifs <;> simp)
  simpa [IntegralBasisData.s] using key

private theorem degreeCompatible_kernel_entry_one (hG : ArithmeticCore.V.Vojta.Good G) (hS : BoundedSmoothModel 𝓑 P₀ y 1 H) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.Index2) (a b : Fin (𝓑.m + 1)) :
    DegreeCompatible F 𝓑.t y (G 1) (G 1 * (1 + H)) (residueKernelEntry 𝓑 e a b) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hm0 : 𝓑.m = 0 := by have := basis_rank_le_of_sized hS; omega
  have hnNonneg : Fintype.card 𝓑.Index2 = 0 := index_card_zero_of_sized_one hS
  have he0 : e = 0 := by omega
  subst he0
  have hENonneg : (C ((0 : ℕ) : F) - X : F[X]) ≠ 0 := by
    rw [Nat.cast_zero, map_zero, zero_sub, neg_ne_zero]
    exact X_ne_zero
  have hEBound : (C ((0 : ℕ) : F) - X : F[X]).natDegree ≤ 1 := by
    rw [Nat.cast_zero, map_zero, zero_sub, natDegree_neg, natDegree_X]
  have key := degree_compatible_const_mul_div_linear 𝓑.transcendental hH le_rfl (hS.basis 0).2
    ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) (C ((0 : ℕ) : F) - X) hENonneg hEBound
    (fun j => (height_coeff_C_sub_X_le _ j).trans (by simp))
  have hsum : (∑ l, 𝓑.dual l * algebraMap F K ((𝓑.table l b a).eval ((0 : ℕ) : F))) =
      𝓑.dual 0 * algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) :=
    Finset.sum_eq_single 0
      (fun l _ hl => absurd (Fin.ext (by rw [Fin.val_zero]; have := l.isLt; omega)) hl)
      (by simp)
  have heq : residueKernelEntry 𝓑 0 a b =
      algebraMap F K ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) * 𝓑.dual 0 /
        aeval 𝓑.t (C ((0 : ℕ) : F) - X) := by
    simp only [residueKernelEntry]
    rw [hsum, mul_comm]
    simp
  rw [heq]
  have hGOne : (1 + 2) ^ (1 + 2) ≤ G 1 := hG.2 1
  refine degree_compatible_mono key (by omega) ?_
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hEvalEq4 : ht ((𝓑.table 0 b a).eval ((0 : ℕ) : F)) ≤ 3 * H + 2 := by
    have := ht_table_eval_natCast_le hS 0 b a 0
    simp only [Nat.cast_zero, Real.log_zero, mul_zero, add_zero, Nat.cast_one] at this ⊢
    norm_num at this
    linarith
  have hLogTwo3 := log_two_le_decimal_bound
  have hGPowerBound : (27 : ℝ) ≤ G 1 := by exact_mod_cast hGOne
  nlinarith

private theorem degreeCompatible_kernel_entry (hG : ArithmeticCore.V.Vojta.Good G) (hS : BoundedSmoothModel 𝓑 P₀ y g H)
    (hg2 : 2 ≤ g) {e : ℕ}
    (he : e ≤ Fintype.card 𝓑.Index2) (a b : Fin (𝓑.m + 1)) :
    DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (residueKernelEntry 𝓑 e a b) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hm : 𝓑.m + 1 ≤ g := basis_rank_le_of_sized hS
  have hn : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  set L := Real.log ((g : ℝ) + 1) with hL
  have hLBound : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hLogELe : Real.log e ≤ L := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · rw [he0, Nat.cast_zero, Real.log_zero]
      exact hLBound
    · exact Real.log_le_log (by exact_mod_cast he0)
        (by have : (e : ℝ) ≤ g := by exact_mod_cast he.trans hn
            linarith)
  have hLogTwo : Real.log (2 * g + 1) ≤ 2 * L := by
    have hp : Real.log (((g : ℝ) + 1) ^ 2) = 2 * Real.log ((g : ℝ) + 1) := by
      rw [Real.log_pow]; norm_num
    rw [hL, ← hp]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hLogBound36 : L ≤ Real.log (2 * g + 1) :=
    Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hLogNonnegE : 0 ≤ Real.log e := Real.log_natCast_nonneg e
  set Hc : ℝ := (2 * g + 1) * H + g * (2 * g + 1) * Real.log e + Real.log (2 * g + 1) with hHEstimate
  have t1 : 0 ≤ (2 * (g : ℝ) + 1) * H := mul_nonneg (by positivity) hH
  have t2 : 0 ≤ (g : ℝ) * (2 * g + 1) * Real.log e := mul_nonneg (by positivity) hLogNonnegE
  have hHeightNonneg16 : 0 ≤ Hc := by rw [hHEstimate]; linarith
  have hHcBound2 : Hc ≤ 2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * L := by
    have hgTwoReal : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    have h1 : (2 * (g : ℝ) + 1) * H ≤ 2 * g ^ 3 * H := by
      apply mul_le_mul_of_nonneg_right _ hH
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 2 - 4 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g) h4]
    have h2 : (g : ℝ) * (2 * g + 1) * Real.log e ≤ g * (2 * g + 1) * L := by
      gcongr
    nlinarith
  have hApprox3 : ∀ j, ht ((C (e : F) - X : F[X]).coeff j) ≤ Hc := fun j =>
    (height_coeff_C_sub_X_le _ j).trans ((ht_natCast_le_log_succ (he.trans hn)).trans (by rw [hHEstimate]; linarith))
  have hENonneg : (C (e : F) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : F[X] => p.coeff 1) h
    simp at this
  have hEBound : (C (e : F) - X : F[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
  have key := degreeCompatible_sum_div_linear hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega)
    hH hHeightNonneg16 hHcBound2 (fun l => 𝓑.dual l) (fun l => (hS.basis l).2)
    (fun l => C ((𝓑.table l b a).eval (e : F))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l j => (ht_coeff_C_le _ j).trans (ht_table_eval_natCast_le hS l b a e)) (C (e : F) - X) hENonneg hEBound hApprox3
  have heq : residueKernelEntry 𝓑 e a b =
      (∑ l, aeval 𝓑.t (C ((𝓑.table l b a).eval (e : F))) * 𝓑.dual l) /
        aeval 𝓑.t (C (e : F) - X) := by
    simp [residueKernelEntry, aeval_C, mul_comm]
  rw [heq]
  exact key

private theorem degreeCompatible_first_point_function (hG : ArithmeticCore.V.Vojta.Good G) (hS : BoundedSmoothModel 𝓑 P₀ y g H)
    (hq : ∀ j, IsGoodPoint 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.Index2) : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (dualEvaluationElement 𝓑 q j) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hn : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hLBound : 0 ≤ Real.log ((g : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hHeightNonneg16 : 0 ≤ 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) := by positivity
  have hX : 2 * ((g : ℝ) ^ 3 * H + g * Real.log (g + 1)) ≤
      2 * g ^ 3 * H + (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
    have : (2 * (g : ℝ)) * Real.log (g + 1) ≤ (2 * g ^ 2 + g + 2) * Real.log (g + 1) := by
      apply mul_le_mul_of_nonneg_right _ hLBound
      nlinarith
    nlinarith
  have key := degreeCompatible_sum_div_linear hG (ι := 𝓑.Index2) 𝓑.transcendental hg2 hn hH hHeightNonneg16 hX
    (fun a => 𝓑.dual a.1) (fun a => (hS.basis a.1).2)
    (fun a => C (inverseEvaluationMatrix 𝓑 q a j) * X ^ (a.2 : ℕ))
    (fun a => (natDegree_C_mul_X_pow_le _ _).trans (by
      have := a.2.isLt
      have := hS.hSuccDegreeLePow a.1
      omega))
    (fun a i => (height_coeff_C_mul_X_pow_le _ _ _).trans (ht_evaluation_entry_le hS hq a j))
    1 one_ne_zero (by simp)
    (fun i => by rw [coeff_one]; split_ifs <;> simpa using hHeightNonneg16)
  have heq : dualEvaluationElement 𝓑 q j = (∑ a, aeval 𝓑.t (C (inverseEvaluationMatrix 𝓑 q a j) *
      X ^ (a.2 : ℕ)) * 𝓑.dual a.1) / aeval 𝓑.t (1 : F[X]) := by
    simp [dualEvaluationElement, IntegralBasisData.s, aeval_C, mul_assoc]
  rw [heq]
  exact key

private theorem degreeCompatible_second_point_function (hG : ArithmeticCore.V.Vojta.Good G) (hS : BoundedSmoothModel 𝓑 P₀ y g H)
    (hq : ∀ j, IsGoodPoint 𝓑 y H (q j))
    (hg2 : 2 ≤ g) (j : 𝓑.Index2) : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (polarBasisElement 𝓑 q j) := by
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hm : 𝓑.m + 1 ≤ g := basis_rank_le_of_sized hS
  have hWitness : ∀ f, (f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual) →
      ht (residueValue (q j) f) ≤ H := fun f hf => ((hq j).2.2 f hf).2
  have key := degreeCompatible_sum_div_linear hG (ι := Fin (𝓑.m + 1)) 𝓑.transcendental hg2 (by simp; omega) hH
    hH (height_le_coefficient_bound (by omega) hH) (fun l => 𝓑.ω l) (fun l => (hS.basis l).1)
    (fun l => C (residueValue (q j) (𝓑.dual l))) (fun l => (natDegree_C _).le.trans (by omega))
    (fun l i => (ht_coeff_C_le _ i).trans (hWitness _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))))
    (X - C (residueValue (q j) 𝓑.t)) (X_sub_C_ne_zero _) (natDegree_X_sub_C _).le
    (fun i => (height_coeff_X_sub_C_le _ i).trans (hWitness _ (Or.inl rfl)))
  have heq : polarBasisElement 𝓑 q j = (∑ l, aeval 𝓑.t (C (residueValue (q j) (𝓑.dual l))) * 𝓑.ω l) /
      aeval 𝓑.t (X - C (residueValue (q j) 𝓑.t)) := by
    simp [polarBasisElement, aeval_C]
  rw [heq]
  exact key

private theorem family_card_bound_le_shifted_pow {n M g : ℕ} (hn : n ≤ g) (hM : M ≤ g) (hg : 1 ≤ g) :
    (1 + 2 * M + n + (n + 1) * (M * M)) + n * (1 + 2 * M + n + (n + 1) * (M * M)) + 2 * n +
      n * n + (n + 1) * n + 2 * (n + 1) ≤ (g + 2) ^ (g + 2) :=
  calc _ ≤ (1 + 2 * g + g + (g + 1) * (g * g)) + g * (1 + 2 * g + g + (g + 1) * (g * g)) + 2 * g +
        g * g + (g + 1) * g + 2 * (g + 1) := by gcongr
    _ = g ^ 4 + 2 * g ^ 3 + 6 * g ^ 2 + 9 * g + 3 := by ring
    _ ≤ (g + 2) ^ (g + 2) := quartic_le_add_two_pow_self hg

end Cases

theorem exists_bounded_auxiliary_family : AdmissibleSetExistence := by
  classical
  intro G hG F K _ _ _ _ 𝓑 P₀ y g H q hS hq hN
  have hm : 𝓑.m + 1 ≤ g := basis_rank_le_of_sized hS
  have hH : 0 ≤ H := height_bound_nonneg_of_sized hS
  have hg1 : 1 ≤ g := by omega
  have hn : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hgGrowth : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have hGrowthReal : ((g : ℝ) + 2) ^ (g + 2) ≤ G g := by exact_mod_cast hgGrowth
  have hgLe : g + 1 ≤ G g := by
    calc g + 1 ≤ (g + 2) ^ 1 := by rw [pow_one]; omega
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hgGrowth
  have hOneH : (0 : ℝ) ≤ 1 + H := by linarith
  set n := Fintype.card 𝓑.Index2 with hnDef
  set L := Real.log ((g : ℝ) + 1) with hL
  have hLBound : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  let tSet : Finset K := {𝓑.t}
  let omegaSet : Finset K := univ.image 𝓑.ω
  let dualSet : Finset K := univ.image 𝓑.dual
  let sSet : Finset K := univ.image 𝓑.s
  let matrixValues : Finset K := ((range (n + 1)) ×ˢ (univ : Finset (Fin (𝓑.m + 1) × Fin (𝓑.m + 1)))).image
      (fun p => residueKernelEntry 𝓑 p.1 p.2.1 p.2.2)
  let fs : Finset K := tSet ∪ omegaSet ∪ dualSet ∪ sSet ∪ matrixValues
  let extensionCandidates : Finset F := ((univ : Finset 𝓑.Index2) ×ˢ fs).image (fun p => residueValue (q p.1) p.2)
  let conj_near_involution : Finset F :=
    (univ : Finset (𝓑.Index2 × 𝓑.Index2)).image (fun p => inverseEvaluationMatrix 𝓑 q p.1 p.2)
  let diffs : Finset F := (range (n + 1) ×ˢ (univ : Finset 𝓑.Index2)).image
    (fun p : ℕ × 𝓑.Index2 => ((p.1 : F) - residueValue (q p.2) 𝓑.t)⁻¹)
  let prods : Finset F := (range (n + 1)).image (fun e : ℕ => ∏ j, ((e : F) - residueValue (q j) 𝓑.t))
  let inverseProducts : Finset F :=
    (range (n + 1)).image (fun e : ℕ => (∏ j, ((e : F) - residueValue (q j) 𝓑.t))⁻¹)
  let cs : Finset F := extensionCandidates ∪ conj_near_involution ∪ diffs ∪ prods ∪ inverseProducts
  let dualEvaluations : Finset K := univ.image (dualEvaluationElement 𝓑 q)
  let polarBasisElements : Finset K := univ.image (polarBasisElement 𝓑 q)
  let Γ : Finset K := fs ∪ dualEvaluations ∪ polarBasisElements ∪ cs.image (algebraMap F K)
  have hFsCases : ∀ f ∈ fs, f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = residueKernelEntry 𝓑 e a b := by
    intro f hf
    rcases mem_union.1 hf with hf | hF
    · rcases mem_union.1 hf with hf | hS'
      · rcases mem_union.1 hf with hf | hD
        · rcases mem_union.1 hf with hT | hW
          · exact Or.inl (mem_singleton.1 hT)
          · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
            exact Or.inr (Or.inl ⟨l, Or.inl rfl⟩)
        · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
          exact Or.inr (Or.inl ⟨l, Or.inr rfl⟩)
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
        exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
    · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
      have he := mem_range.1 (mem_product.1 hp).1
      exact Or.inr (Or.inr (Or.inr ⟨e, by omega, a, b, rfl⟩))
  have hcs : ∀ c ∈ cs, IsSpecialConstant 𝓑 q c := by
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · rcases mem_union.1 hc with hc | hc
      · rcases mem_union.1 hc with hc | hc
        · rcases mem_union.1 hc with hc | hc
          · obtain ⟨⟨j, f⟩, hp, rfl⟩ := mem_image.1 hc
            exact Or.inl ⟨j, f, hFsCases f (mem_product.1 hp).2, rfl⟩
          · obtain ⟨⟨a, j⟩, -, rfl⟩ := mem_image.1 hc
            exact Or.inr (Or.inl ⟨a, j, rfl⟩)
        · obtain ⟨⟨e, j⟩, hp, rfl⟩ := mem_image.1 hc
          have he := mem_range.1 (mem_product.1 hp).1
          exact Or.inr (Or.inr ⟨e, by omega, Or.inl ⟨j, rfl⟩⟩)
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
        have he := mem_range.1 he
        exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inl rfl)⟩)
    · obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      have he := mem_range.1 he
      exact Or.inr (Or.inr ⟨e, by omega, Or.inr (Or.inr rfl)⟩)
  have hconst : ∀ c ∈ cs, DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) (algebraMap F K c) := by
    intro c hc
    refine degree_compatible_mono (degree_compatible_constant 𝓑.t y c) (Nat.zero_le _) ?_
    calc ht c ≤ evaluationConstantHeightBound g H := ht_admissible_constant_le hS hq hN (hcs c hc)
      _ ≤ ((g : ℝ) + 2) ^ (g + 2) * (1 + H) := height_bound_le_shifted_pow_mul hg1 hH
      _ ≤ G g * (1 + H) := by gcongr
  have hbasis : ∀ f, DegreeCompatible F 𝓑.t y g H f → DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) f := by
    intro f hf
    refine degree_compatible_mono hf (by omega) ?_
    have : (g : ℝ) + 1 ≤ G g := by exact_mod_cast hgLe
    nlinarith
  have hempty : g = 1 → IsEmpty 𝓑.Index2 := by
    intro h1
    subst h1
    exact Fintype.card_eq_zero_iff.1 (index_card_zero_of_sized_one hS)
  have hCasesImplies : ∀ f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ n, ∃ a b, f = residueKernelEntry 𝓑 e a b) → f ∈ fs := by
    rintro f (rfl | ⟨l, rfl | rfl⟩ | ⟨a, rfl⟩ | ⟨e, he, a, b, rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_singleton_self _))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))
    · exact mem_union_right _ (mem_image.2 ⟨(e, a, b), mem_product.2 ⟨mem_range.2 (by omega),
        mem_univ _⟩, rfl⟩)
  have hcs' : ∀ c, IsSpecialConstant 𝓑 q c → c ∈ cs := by
    rintro c (⟨j, f, hf, rfl⟩ | ⟨a, j, rfl⟩ | ⟨e, he, ⟨j, rfl⟩ | rfl | rfl⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(j, f), mem_product.2 ⟨mem_univ _, hCasesImplies f hf⟩, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, j), mem_univ _, rfl⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(e, j), mem_product.2 ⟨mem_range.2 (by omega), mem_univ _⟩, rfl⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩))
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_range.2 (by omega), rfl⟩)
  refine ⟨Γ, ?_, ?_, ?_, by omega⟩
  ·
    have c1 : Γ.card ≤ (fs ∪ dualEvaluations ∪ polarBasisElements).card + (cs.image (algebraMap F K)).card := card_union_le _ _
    have c2 : (fs ∪ dualEvaluations ∪ polarBasisElements).card ≤ (fs ∪ dualEvaluations).card + polarBasisElements.card :=
        card_union_le _ _
    have finiteness_branch_of_auxiliary_results : (fs ∪ dualEvaluations).card ≤ fs.card + dualEvaluations.card := card_union_le _ _
    have slotLabels : fs.card ≤ (tSet ∪ omegaSet ∪ dualSet ∪ sSet).card + matrixValues.card := card_union_le _ _
    have widthFactor : (tSet ∪ omegaSet ∪ dualSet ∪ sSet).card ≤ (tSet ∪ omegaSet ∪ dualSet).card + sSet.card := card_union_le _ _
    have hPowerLower2 : (tSet ∪ omegaSet ∪ dualSet).card ≤ (tSet ∪ omegaSet).card + dualSet.card := card_union_le _ _
    have hLowerBound6 : (tSet ∪ omegaSet).card ≤ tSet.card + omegaSet.card := card_union_le _ _
    have hC8Le : tSet.card = 1 := card_singleton _
    have inertia_of_inputs : omegaSet.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have hQPowBound2 : dualSet.card ≤ 𝓑.m + 1 := card_image_le.trans (by simp)
    have constant_statement_holds : sSet.card ≤ n := card_image_le.trans (by simp [hnDef])
    have hWeightLe4 : matrixValues.card ≤ (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) :=
      card_image_le.trans (by simp [card_product])
    have hDiffOneThreeBound : dualEvaluations.card ≤ n := card_image_le.trans (by simp [hnDef])
    have hFourteen : polarBasisElements.card ≤ n := card_image_le.trans (by simp [hnDef])
    have hImageBound8 : (cs.image (algebraMap F K)).card ≤ cs.card := card_image_le
    have hSmallConst : cs.card ≤ (extensionCandidates ∪ conj_near_involution ∪ diffs ∪ prods).card +
        inverseProducts.card := card_union_le _ _
    have hProdUnionBound : (extensionCandidates ∪ conj_near_involution ∪ diffs ∪ prods).card ≤ (extensionCandidates ∪
        conj_near_involution ∪ diffs).card + prods.card :=
      card_union_le _ _
    have hDiffUnionBound : (extensionCandidates ∪ conj_near_involution ∪ diffs).card ≤ (extensionCandidates ∪
        conj_near_involution).card + diffs.card := card_union_le _ _
    have hPairUnionBound : (extensionCandidates ∪ conj_near_involution).card ≤ extensionCandidates.card +
        conj_near_involution.card := card_union_le _ _
    have hBlockZeroEstimate : extensionCandidates.card ≤ n * fs.card := card_image_le.trans (by simp [card_product, hnDef])
    have hBlockOneEstimate : conj_near_involution.card ≤ n * n := card_image_le.trans (by simp [hnDef])
    have hDiffsCard : diffs.card ≤ (n + 1) * n := card_image_le.trans (by simp [card_product, hnDef])
    have hDiffThree : prods.card ≤ n + 1 := card_image_le.trans (by simp)
    have hNatBound3 : inverseProducts.card ≤ n + 1 := card_image_le.trans (by simp)
    have hTwentyLeC : extensionCandidates.card ≤ n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) :=
      hBlockZeroEstimate.trans (Nat.mul_le_mul_left _ (by omega))
    calc Γ.card ≤ (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) +
          n * (1 + 2 * (𝓑.m + 1) + n + (n + 1) * ((𝓑.m + 1) * (𝓑.m + 1))) + 2 * n + n * n +
          (n + 1) * n + 2 * (n + 1) := by omega
      _ ≤ (g + 2) ^ (g + 2) := family_card_bound_le_shifted_pow hn hm hg1
      _ ≤ G g := hgGrowth
  ·
    intro f hf
    have hGGLe : G g ≤ G (G g) := hG.1 (by omega)
    suffices h : DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H)) f from
      degree_compatible_mono h hGGLe (by gcongr)
    have hGH : (0 : ℝ) ≤ G g * (1 + H) := mul_nonneg (Nat.cast_nonneg _) hOneH
    rcases mem_union.1 hf with hf | hc
    · rcases mem_union.1 hf with hf | hk
      · rcases mem_union.1 hf with hf | hp
        · rcases mem_union.1 hf with hf | hF
          · rcases mem_union.1 hf with hf | hS'
            · rcases mem_union.1 hf with hf | hD
              · rcases mem_union.1 hf with hT | hW
                · rw [mem_singleton.1 hT]
                  exact degree_compatible_mono (degree_compatible_parameter 𝓑.t y) (by omega) hGH
                · obtain ⟨l, -, rfl⟩ := mem_image.1 hW
                  exact hbasis _ (hS.basis l).1
              · obtain ⟨l, -, rfl⟩ := mem_image.1 hD
                exact hbasis _ (hS.basis l).2
            · obtain ⟨a, -, rfl⟩ := mem_image.1 hS'
              rcases Nat.lt_or_ge g 2 with hg2 | hg2
              · exact ((hempty (by omega)).false a).elim
              · exact degreeCompatible_differential_coeff hG hS hg2 a
          · obtain ⟨⟨e, a, b⟩, hp, rfl⟩ := mem_image.1 hF
            have he : e ≤ n := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hp).1)
            rcases Nat.lt_or_ge g 2 with hg2 | hg2
            · have hgAux16 : g = 1 := by omega
              subst hgAux16
              exact degreeCompatible_kernel_entry_one hG hS         he a b
            · exact degreeCompatible_kernel_entry hG hS hg2 he a b
        · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
          rcases Nat.lt_or_ge g 2 with hg2 | hg2
          · exact ((hempty (by omega)).false j).elim
          · exact degreeCompatible_first_point_function hG hS hq hg2 j
      · obtain ⟨j, -, rfl⟩ := mem_image.1 hk
        rcases Nat.lt_or_ge g 2 with hg2 | hg2
        · exact ((hempty (by omega)).false j).elim
        · exact degreeCompatible_second_point_function hG hS hq hg2 j
    · obtain ⟨c, hc', rfl⟩ := mem_image.1 hc
      exact hconst c hc'
  ·
    have hFsMemGamma : ∀ f ∈ fs, f ∈ Γ := fun f h =>
      mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    refine ⟨hFsMemGamma _ (hCasesImplies _ (Or.inl rfl)),
      fun l => ⟨hFsMemGamma _ (hCasesImplies _ (Or.inr (Or.inl ⟨l, Or.inl rfl⟩))),
      hFsMemGamma _ (hCasesImplies _ (Or.inr (Or.inl ⟨l, Or.inr rfl⟩)))⟩,
      fun a => hFsMemGamma _ (hCasesImplies _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))), fun j => ⟨?_, ?_⟩,
      fun e he a b => hFsMemGamma _ (hCasesImplies _ (Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)))),
      fun c hc => mem_union_right _ (mem_image_of_mem _ (hcs' c hc))⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_univ j))))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end ArithmeticResults.Curves2
