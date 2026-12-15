/- Reading edition
Combines a nonarchimedean determinant estimate with finite place restriction and linearity
of directional logarithmic derivatives to bound conjugate minors.
-/

import P.Arithmetic.P.PlaceCostMinorFramework

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open NumberField Module ArithmeticCore.One

namespace NonarchimedeanMinorBound

variable {k : Type} [Field k] {d s : ℕ}


theorem smul_matrix_mul_row_eq_sum (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem matrix_mul_entry_div_eq_sum {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem logDerivDirection_matrix_mul (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    directionalLogDeriv t ((C * v) b) f = ∑ b', C b b' * directionalLogDeriv t (v b') f := by
  simp only [directionalLogDeriv, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem lies_over_of_composed_place {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : FinitePlaceRestrictionExists) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : NestedPowerBound (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : IsCompatibleOver P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : NestedPowerBound (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end NonarchimedeanMinorBound

open NonarchimedeanMinorBound in
theorem nonarchimedean_minor_bound_holds : NonarchimedeanMinorBound := by
  intro hInput hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ hTransferCost W w P m C hG hVectorCard hW hψ hSubobject
  obtain ⟨-, -, -, -, hFifth, hSixth⟩ := hG
  have hentry : ∀ b a, P a (residueRatio x₀ ((C * v) b)) ≤ Real.exp (hTransferCost (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, hCProp⟩ := hSubobject b
    refine hVectorCard (P a) w ((C * v) b) c e (lies_over_of_composed_place hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := hFifth fun b' => t * C b b'
      exact ⟨γ, by rwa [smul_matrix_mul_row_eq_sum]⟩
    · intro f hf hFProp
      obtain ⟨l, hxl, hVl⟩ := hSixth f hf hFProp
      have h1 : (C * V) b l / x l = directionalLogDeriv (lmulCharpolyCoeffs k d x₀) ((C * v) b) f := by
        rw [matrix_mul_entry_div_eq_sum, logDerivDirection_matrix_mul]
        simp only [hVl]
      have h2 := hCProp l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine hInput L W.val s (Matrix.of fun b a => ψ a (residueRatio x₀ ((C * v) b)))
    (fun a => (Real.exp (hTransferCost (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (residueRatio x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end ArithmeticCore.UniformExplicitBoundsForm
