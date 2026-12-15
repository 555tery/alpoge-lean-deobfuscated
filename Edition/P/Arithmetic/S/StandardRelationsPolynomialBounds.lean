/- Reading edition
Constructs a guard polynomial, homogenised compositions and coordinate constraints for a
scaled tangent model, evaluates them, bounds their degrees and heights, and uses this to
show the standard relations are definable.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces
public import P.Arithmetic.P.PolynomialSizeArithmetic
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic
open Fintype (card)

namespace StandardRelations

section TranscendenceBasisAlgSize
variable {ν : Type}

theorem sized_prod {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, Sized2 d b (f i)) : Sized2 (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Bounded2 0 (1 : MvPolynomial ν ℤ) := by
      simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using sized_C h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := sized_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact sized_mono h (by ring_nf; omega) (by ring_nf; omega)

theorem sized_pow2 {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized2 d b F) (k : ℕ) :
    Sized2 (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := sized_prod (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem sized_int_combination {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, Sized2 d b (M i)) :
    Sized2 d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show PolynomialBoundProperties.coeffNatAbsSum5 _ ≤ _
    refine (PolynomialBoundProperties.coeff_norm_sum_le10 _ _).trans ?_
    calc ∑ i ∈ s, PolynomialBoundProperties.coeffNatAbsSum5 (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (PolynomialBoundProperties.coeff_norm_mul_le6 _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', PolynomialBoundProperties.coeff_norm_monomial7]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem sized_map_rename {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized2 d b F) (f : ν → ν') :
    Sized2 d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact PolynomialBoundProperties.bounded_rename25 (hF.2 k) f⟩

end TranscendenceBasisAlgSize

section ScaledEmbedding
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem regular_iff_eval_zero_and_guard_ne_zero {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular2 c t ϑ ↔ evalCoeffPoly c t ϑ 𝒮.W = 0 ∧ evalCoeffPoly c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [ScaledEmbedding.Regular2, ScaledEmbedding.coord2, guard, evalCoeffPoly, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem eval_B_ne_zero_of_guard {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : evalCoeffPoly c t ϑ (guard 𝒮) ≠ 0) : evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, evalCoeffPoly, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def clearedDenominatorPoly (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem eval_cleared_denominator_poly {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : evalCoeffPoly c t ϑ 𝒮.B ≠ 0) :
    evalCoeffPoly c t ϑ (clearedDenominatorPoly 𝒮 P g) = MvPolynomial.aeval (𝒮.coord2 c t ϑ) P * evalCoeffPoly c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [clearedDenominatorPoly, evalCoeffPoly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hExponentSumLe : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hExponentSumLe ⊢
  simp only [evalCoeffPoly] at hB
  simp only [ScaledEmbedding.coord2, evalCoeffPoly, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB hExponentSumLe]
  simp [evaluationHom2]
  field_simp

def coordinateConstraint (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem evalCoeffPoly_coordinateConstraint {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    evalCoeffPoly c t ϑ (coordinateConstraint 𝒮 e j) = evalCoeffPoly c t ϑ (𝒮.A (.inl (e j))) - t j * evalCoeffPoly c t ϑ 𝒮.B := by
  simp [coordinateConstraint, evalCoeffPoly, evaluationHom2]

def liftEmpty (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem evalCoeffPoly_liftEmpty {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (liftEmpty F) = evalCoeffPoly c t ϑ F := by
  unfold evalCoeffPoly liftEmpty
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evaluationHom2]
  · rcases i with i | i <;> simp [evaluationHom2]

end ScaledEmbedding

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem sized_guard {g : ℕ} (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) :
    Sized2 (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := sized_mul (sized_derivative hW)
    (sized_prod Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => sized_mul (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem sized_homogenizedComp {g : ℕ} (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : Bounded2 g P) :
    Sized2 ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (clearedDenominatorPoly 𝒮 P g) := by
  refine sized_int_combination _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (PolynomialBoundProperties.exponent_le_total_degree_of_mem_support4 P hα l).trans hP.1
  have hMonomialProductBound := sized_prod Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    sized_mono (sized_pow2 (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have hRemainingPowerBound := sized_mono (sized_pow2 hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := sized_mul hMonomialProductBound hRemainingPowerBound
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sized_coordinateConstraint {g : ℕ} (hB : Sized2 g g 𝒮.B) (hA : ∀ l, Sized2 g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    Sized2 g (g + 3) (coordinateConstraint 𝒮 e j) := by
  have hX : Sized2 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    sized_C (PolynomialBoundProperties.bounded_X _)
  have h := sized_mul hX hB
  exact sized_sub (sized_mono (hA _) le_rfl (by omega)) (sized_mono h (by omega) (by omega))

theorem le_admissible_growth_of_le_scaled_cube {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have hSixteenLeFourthPow : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ hSixteenLeFourthPow
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ baseGrowth a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end StandardRelations

open StandardRelations in
theorem standard_relations_definable : standardRelationsDefinable := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : Sized2 g g 𝒮.W := hW
  have hB' : Sized2 g g 𝒮.B := hB
  have hA' : ∀ l, Sized2 g g (𝒮.A l) := hA
  set x := a + g + 2 with hxDef
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have hCubeEq : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => liftEmpty (guard 𝒮),
    Sum.elim (fun i => liftEmpty (clearedDenominatorPoly 𝒮 (ρ i) g)) (fun j => liftEmpty (coordinateConstraint 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine sized_mono (sized_map_rename (sized_guard 𝒮 hW' hB' hA') _) (le_admissible_growth_of_le_scaled_cube hG g ?_) (le_admissible_growth_of_le_scaled_cube hG g ?_)
    · rw [← hxDef, hCubeEq]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← hxDef, hCubeEq]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine sized_mono (sized_map_rename (sized_homogenizedComp 𝒮 hB' hA' (hρ i)) _) (le_admissible_growth_of_le_scaled_cube hG g ?_)
        (le_admissible_growth_of_le_scaled_cube hG g ?_)
      · rw [← hxDef, hCubeEq]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← hxDef, hCubeEq]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine sized_mono (sized_map_rename (sized_coordinateConstraint 𝒮 hB' hA' e j) _) (le_admissible_growth_of_le_scaled_cube hG g ?_)
        (le_admissible_growth_of_le_scaled_cube hG g ?_)
      · rw [← hxDef, hCubeEq]; nlinarith
      · rw [← hxDef, hCubeEq]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j hRegFirst hD
      rw [evalCoeffPoly_liftEmpty] at hD
      obtain ⟨witness, ht⟩ := h ((regular_iff_eval_zero_and_guard_ne_zero 𝒮 c t ϑ).2 ⟨hRegFirst, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [evalCoeffPoly_liftEmpty, eval_cleared_denominator_poly 𝒮 c t ϑ _ (hρ i).1 (eval_B_ne_zero_of_guard 𝒮 (.inr i) hD), witness i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [evalCoeffPoly_liftEmpty, evalCoeffPoly_coordinateConstraint]
        have hB0 := eval_B_ne_zero_of_guard 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [ScaledEmbedding.coord2] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨hRegFirst, hD⟩ := (regular_iff_eval_zero_and_guard_ne_zero 𝒮 c t ϑ).1 hreg
      have hD' : evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (liftEmpty (guard 𝒮)) ≠ 0 := by rwa [evalCoeffPoly_liftEmpty]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := eval_B_ne_zero_of_guard 𝒮 (.inr i) hD
        have h2 := h (.inl i) hRegFirst hD'
        simp only [Sum.elim_inl] at h2
        rw [evalCoeffPoly_liftEmpty, eval_cleared_denominator_poly 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := eval_B_ne_zero_of_guard 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) hRegFirst hD'
        simp only [Sum.elim_inr] at h2
        rw [evalCoeffPoly_liftEmpty, evalCoeffPoly_coordinateConstraint, sub_eq_zero] at h2
        simp only [ScaledEmbedding.coord2]
        rw [div_eq_iff hB0, h2]
end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
