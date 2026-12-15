/- Reading edition
Combines frame bounds and scaled size estimates for traces of monomials to bound the
logarithmic control parameter of a lattice basis.
-/

module
public import P.Arithmetic.B.BoundedTraceCoordinateRecovery
public import P.Arithmetic.L.LagrangeCoefficientConstantBound
public import P.Arithmetic.T.TraceHeightBasisControl
import all P.Arithmetic.T.TraceHeightBasisControl

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem basis_control_factor_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hNormComparison : n * D ≤ B) : basisControlFactor m n D B ≤ G^[i + 25] b := by
  unfold basisControlFactor
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.add_one_le_iterate_succ hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.twice_pow_le (hG.factorial_le_growth hn) hn1
  have hc : ⌈lagrangeCoeffConstant B⌉₊ + 1 ≤ G^[i + 11] b := hG.add_one_le_iterate_succ (hG.eventually_ceil_mul_lambda_le
      (lagrange_coeff_constant_le_iterate hG hB))
  have h3 : (m + 1) * (⌈lagrangeCoeffConstant B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.val_prod_le_add (hG.val_prod_le_add (hG.up (hG.add_one_le_iterate_succ hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.val_prod_le_add hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.val_prod_le_add hsq (hG.two_pow_le_growth hn))
        (hG.up (hG.add_one_le_iterate_succ (hNormComparison.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.twice_pow_le h4 (hG.up hn1 (by omega))
  exact hG.up (hG.val_prod_le_add (hG.up h2 (by omega)) (hG.val_prod_le_add h3 (hG.up h5 (by omega)))) (by omega)

theorem FrameSystem.exists_bounded_lattice_basis_of_traces {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : FrameSystem F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (hNormComparison : n * D ≤ B) (hE : S.FrameBounds E k n D)
    (hu : LinearIndependent F u) (hSpan : Submodule.span F (Set.range u) = E)
    (hStepError : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (scaledHeightSize F J).size
      (((S.frame c).tracePoly (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ BoundedLatticeBasis E (S.levelLattice E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have hMul3 : ∀ a, u a ∈ E := fun a => hSpan ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (scaledHeightSize F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).trivializedProductTraceCoeff k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.exists_bounded_trace_reconstruction hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (hMul3 a)) (hStepError c)
  choose γ I P hγ hP hx using hex
  have hPowBound8 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have hZeroTerm : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).tracePoly ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (hMul3 a)).pow (j + 1)).tracePoly_natDegree_le).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have hCardBound6 : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.card_prod_le_iterate_succ (hG.up hΦ (by omega)) (hG.card_prod_le_iterate_succ (hG.up (hG.natCard_fin_le_iterate hm) (by omega))
      (hG.card_prod_le_iterate_succ (hG.up (hG.natCard_fin_le_iterate hn) (by omega)) (hG.natCard_fin_le_iterate
          (hG.add_one_le_iterate_succ (hNormComparison.trans hB)))))
  have hCardLe46 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.card_prod_le_iterate_succ (hG.up hΦ (by omega)) (hG.card_prod_le_iterate_succ (hG.natCard_fin_le_iterate hm)
        (hG.natCard_fin_le_iterate hm))) (by omega)
  obtain ⟨N₁, hN₁, hLogFirst, hval₁, hFirstSpec4⟩ := exists_bounded_common_denominator3 (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).tracePoly ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) hCardBound6 fun q => by
    have := hStepError q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [hPowBound8] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, hLogSecond, hval₂, hSecondSpec3⟩ := exists_bounded_common_denominator3 (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) hCardLe46 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨basisControlFactor m n D B * N₁ ^ (n + 1) * N₂, ?_, basis_control_of_trace_and_inverse hNormComparison hE hu hSpan hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => hSecondSpec3 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.val_add_le (hG.val_add_le le_rfl (hG.up (hG.val_prod_le_add (hG.up (hG.add_one_le_iterate_succ hn)
          (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < basisControlFactor m n D B := by
      exact_mod_cast (show 0 < basisControlFactor m n D B by unfold basisControlFactor; positivity)
    have hMulEvalBound : Real.log (basisControlFactor m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast basis_control_factor_le_iterate hG hm hn hB hNormComparison)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left hLogFirst (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add hMulEvalBound h1) hLogSecond
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hZeroTerm c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact hFirstSpec4 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hZeroTerm c a j i hj (by omega), map_zero]; positivity

end ArithmeticCore.FrobeniusProjectiveFiltration
