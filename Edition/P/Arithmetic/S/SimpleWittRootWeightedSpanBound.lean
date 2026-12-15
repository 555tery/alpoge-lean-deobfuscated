/- Reading edition
Formulates and derives a weighted span bound for a Witt polynomial root using bounds on
coefficients, its initial coordinate and the inverse derivative coordinate.
-/

import P.Arithmetic.F.FilteredChartTreesAndWittSubstitutions
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.Arithmetic.A.AuxiliaryCertificatesAndSelectionMonotonicity
import P.Vojta.W.WittFiltrationAndScaledRootExpansions

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.Sized2
open Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation

def HasSimpleRootWeightBound (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, WittWeightBound p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        WittWeightBound p K n x c (WittVector.teichmuller p u) →
    WittWeightBound p K n x c' θ

theorem simple_root_weight_bound_of_input (hs : weightedSpanLawsStatement) (G c n : ℕ) :
    HasSimpleRootWeightBound G c n (coefficientBound4 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg hGCoeff hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hAddMem, -, int, hScalarMem, mulI, -⟩ := hs p K n η S x
  have hWeightedMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → WittWeightBound p K n x a z →
      WittWeightBound p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hBoundZero : ∀ a : ℕ, WittWeightBound p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hBoundPow : ∀ {a : ℕ} {z : WittVector p S}, WittWeightBound p K n x a z → ∀ m : ℕ,
      WittWeightBound p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have hPowMem2 : ∀ {a : ℝ} {y : S}, y ∈ evalSpace p K n x a → ∀ m : ℕ,
      y ^ m ∈ evalSpace p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hAddMem _ _ _ _ ih hy
  have hSumSpan : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, WittWeightBound p K n x C (f k)) →
      WittWeightBound p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (WittWeightBound p K n x C) (fun a b ha hb => (hScalarMem C a b ha hb).1)
        (hBoundZero C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ evalSpace p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := hPowMem2 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ evalSpace p K n x
      (coefficientBound4 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show coefficientBound4 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hInitialPartBound : WittWeightBound p K n x (coefficientBound4 G c i) (wittPrefix θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [wittPrefix, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [wittPrefix, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hEvalInitialBound : WittWeightBound p K n x (c + G * coefficientBound4 G c i : ℕ) (g.eval (wittPrefix θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hSumSpan _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hWeightedMono (by gcongr) (mulI _ _ _ _ (hg k) (hBoundPow hInitialPartBound k))
      have hCoeffEq := eval_coeff_eq_prefix_add_derivative2 (j := i + 1) g θ (by omega)
      rw [hGCoeff] at hCoeffEq
      simp only [WittVector.zero_coeff] at hCoeffEq
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hThetaCoeff : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (wittPrefix θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hCoeffEq.symm - θ.coeff (i + 1) * hD
      rw [hThetaCoeff]
      refine Submodule.neg_mem _ ?_
      have hm := hAddMem _ _ _ _ (hu0 (i + 1) hj) (hEvalInitialBound (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * coefficientBound4 G c i) ≤ coefficientBound4 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * coefficientBound4 G c i
        nlinarith [Nat.zero_le (coefficientBound4 G c i)]
      calc _ = ((c + (c + G * coefficientBound4 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c hj.le) (main j hj)

end ArithmeticCore.UniformSelection.Loc.Sized2
