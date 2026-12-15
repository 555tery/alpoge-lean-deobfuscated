/- Reading edition
Evaluates a discriminant guard and a weighted derivative polynomial built from partial
derivatives of a relation, shows the tangent relation is equivalent to their vanishing
pattern, and bounds their sizes cubically.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces
public import P.Arithmetic.H.HomogeneousSubstitutionSizeBounds
public import P.Arithmetic.L.LogDerivativeLinearityAndSize
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PositivelyHomogeneous
  ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SumLift
open Fintype (card)

namespace TangentRelation2

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem eval_coeff_poly_mul2 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalCoeffPoly c t ϑ (p * q) = evalCoeffPoly c t ϑ p * evalCoeffPoly c t ϑ q := Polynomial.eval₂_mul _ _

theorem evalCoeffPoly_sum {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalCoeffPoly c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, evalCoeffPoly c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem evalCoeffPoly_prod {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalCoeffPoly c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, evalCoeffPoly c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (emb : γ → π)

def exists_shift_large_norm_denominator : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  SumLift.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def tangentRelationPoly (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, SumLift.lift emb (homogeneousSubstitution4 (pderiv l ρ) 𝒮.A 𝒮.B D) * liftedLogDerivNumerator 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem evalCoeffPoly_discGuard : evalCoeffPoly p t ϑ (exists_shift_large_norm_denominator 𝒮 emb) = evalCoeffPoly (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    evalCoeffPoly (p ∘ emb) t ϑ 𝒮.B * ∏ l, evalCoeffPoly (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [exists_shift_large_norm_denominator, SumLift.eval_coeff_poly_lift, eval_coeff_poly_mul2, eval_coeff_poly_mul2, evalCoeffPoly_prod]

theorem evalCoeffPoly_derivPoly (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : evalCoeffPoly (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : evalCoeffPoly (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, evalCoeffPoly (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    evalCoeffPoly p t ϑ (tangentRelationPoly 𝒮 emb ρ D Z) = evalCoeffPoly (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      evalCoeffPoly (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.coord2 (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.coord2 (p ∘ emb) t ϑ l * 𝒮.logDeriv4 (p ∘ emb) t ϑ (fun k => evaluationHom2 p t (Z k)) l) := by
  rw [tangentRelationPoly, evalCoeffPoly_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : evalCoeffPoly (p ∘ emb) t ϑ (homogeneousSubstitution4 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      evalCoeffPoly (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.coord2 (p ∘ emb) t ϑ) (pderiv l ρ) :=
    eval2_homogeneous_substitution (evaluationHom2 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [eval_coeff_poly_mul2, SumLift.eval_coeff_poly_lift, hH, eval_log_deriv_numerator 𝒮 emb p t ϑ Z l hW (hA l) hB, ScaledEmbedding.coord2]
  field_simp
  ring


theorem tangent_condition_iff_eval (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.Regular2 (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.coord2 (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.coord2 (p ∘ emb) t ϑ l * 𝒮.logDeriv4 (p ∘ emb) t ϑ (fun k => evaluationHom2 p t (Z k)) l) = 0) ↔
    (evalCoeffPoly (p ∘ emb) t ϑ 𝒮.W = 0 → evalCoeffPoly p t ϑ (exists_shift_large_norm_denominator 𝒮 emb) ≠ 0 →
      evalCoeffPoly p t ϑ (tangentRelationPoly 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h hWitness33 hden
    rw [evalCoeffPoly_discGuard] at hden
    obtain ⟨hWBNeZero, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp hWBNeZero
    rw [Finset.prod_ne_zero_iff] at hA
    rw [evalCoeffPoly_derivPoly 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨hWitness33, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨hWitness33, hW, hc⟩
    by_cases hB : evalCoeffPoly (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [ScaledEmbedding.coord2, hB, div_zero]) (hc l)
    have hA : ∀ l, evalCoeffPoly (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h hWitness33 (by
      rw [evalCoeffPoly_discGuard]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [evalCoeffPoly_derivPoly 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem cube_bounds {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem sized_discGuard (hInj30 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : Sized2 x x 𝒮.W) (hB : Sized2 x x 𝒮.B) (hA : ∀ l, Sized2 x x (𝒮.A l)) :
    Sized2 (128 * x ^ 3) (128 * x ^ 3) (exists_shift_large_norm_denominator 𝒮 emb) := by
  have hCardProductBound : Sized2 (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := product_size_prod_pow 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := SumLift.sized_lift hInj30 (sized_mul (sized_mul (sized_derivative hW) hB) hCardProductBound)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cube_bounds (by omega) hl
  refine sized_mono h ?_ ?_
  · linarith
  · nlinarith

theorem sized_derivPoly (hInj30 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : Bounded2 x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hDataZ : ∀ k, Bounded2 x (Z k)) (hW : Sized2 x x 𝒮.W)
    (hB : Sized2 x x 𝒮.B) (hA : ∀ l, Sized2 x x (𝒮.A l)) :
    Sized2 (128 * x ^ 3) (128 * x ^ 3) (tangentRelationPoly 𝒮 emb ρ (2 * x) Z) := by
  have hEntryBound : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), Sized2 (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (SumLift.lift emb (homogeneousSubstitution4 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * liftedLogDerivNumerator 𝒮 emb Z l) := fun l _ =>
    sized_mul (SumLift.sized_lift hInj30 (sized_homogenized_substitution (pderiv l ρ) (PolynomialBoundProperties.bounded_pderiv hρ l) 𝒮.A 𝒮.B hA hB))
      (sized_log_deriv_numerator 𝒮 hInj30 hDataZ hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, hLastBound⟩ := cube_bounds (by omega) hl
  refine sized_mono (sized_sum _ _ hEntryBound) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem scaled_cube_le_admissible_growth {a g : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end TangentRelation2

open TangentRelation2 in
theorem tangent_relation_definable : tangentRelationDefinable := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have hInj30 : Function.Injective (Sum.inl : γ → γ ⊕ IntegralVars γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ IntegralVars γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have hDataZ : ∀ k, Bounded2 (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact PolynomialBoundProperties.polynomial_bound_mono (by omega) (PolynomialBoundProperties.bounded_X _)
    · exact PolynomialBoundProperties.bounded_zero _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : Sized2 (a + g + 2) (a + g + 2) 𝒮.W := sized_mono hW (by omega) (by omega)
  have hB' : Sized2 (a + g + 2) (a + g + 2) 𝒮.B := sized_mono hB (by omega) (by omega)
  have hA' : ∀ l, Sized2 (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => sized_mono (hA l) (by omega) (by omega)
  have hG' := scaled_cube_le_admissible_growth (g := g) hG
  refine ⟨exists_shift_large_norm_denominator 𝒮 Sum.inl, tangentRelationPoly 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    sized_mono (sized_discGuard 𝒮 Sum.inl hInj30 hx (by omega) hW' hB' hA') hG' hG',
    sized_mono (sized_derivPoly 𝒮 Sum.inl hInj30 hx (by omega) (by omega) (by omega) (ρ i)
      (PolynomialBoundProperties.polynomial_bound_mono (by omega) (hρ i)) Z hDataZ hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (PolynomialBoundProperties.total_degree_pderiv_le _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => evaluationHom2 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ directionVectors u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, evaluationHom2, directionVectors]
  have h := tangent_condition_iff_eval 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
