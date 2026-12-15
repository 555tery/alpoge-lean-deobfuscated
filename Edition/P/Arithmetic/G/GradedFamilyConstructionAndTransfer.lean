/- Reading edition
Derives grading from geodesic profiles and transfers it through integer transvections and
matrices that act surjectively modulo prime powers at most good primes.
-/

import P.Arithmetic.D.DegreeTransferReductionStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.StructuralData
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem prime_pow_le_exp_of_log_le (n : ℕ) {logP2 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ logP2) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * logP2) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp logP2 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp logP2 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * logP2) := by rw [← Real.exp_nat_mul]

theorem graded_family_of_first_step : GeodesicGradingReduction := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hVLeft, hVRight, -, -, -, -, -, -, -, -, -, hVTail, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold StructuralData
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hVLeft Z z π hC _ hq
  obtain ⟨E, hE⟩ := hVRight ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, hVTail _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact prime_pow_le_exp_of_log_le n P (S.hP P hP).2

theorem graded_family_of_core_laws : GradedTransvectionReduction := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVMid, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hEighth, hNinth, -, -, -, -, hWPart, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold StructuralData at hF ⊢
  refine hEighth S _ _ _ _ (hNinth S _ _ _ _ hF (hWPart S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, hVMid _ Z E p α γ β χ hE hαγ hu⟩

theorem graded_family_of_homogeneity : GradedMatrixTransferReduction := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVAux, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hEighth, hNinth, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold StructuralData at hF ⊢
  refine hEighth S _ _ _ _ (hNinth S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hVAux _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.StructuralData
