/- Reading edition
Combines a simple polynomial relation, implicit differentiation, inversion and bounded
polynomial evaluation to control the size of a germ derivative.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements
public import P.Vojta.E.EndpointWeightAndGermBasicsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates (coeff_l1_norm_neg coeff_l1_norm_mul_le coeff_l1_norm_sum_le coeff_l1_norm_monomial)
open Fintype (card)

namespace DerivativeClosureFromGermBounds

def negDotProductMulVar (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem coeff_l1_norm_X {σ : Type} (i : σ) : coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, coeff_l1_norm_monomial]
  rfl

theorem small_generic_linear_form {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    Small2 N b (negDotProductMulVar s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (coeff_l1_norm_mul_le _ _).trans ?_
    rw [coeff_l1_norm_neg, coeff_l1_norm_X, mul_one]
    refine (coeff_l1_norm_sum_le _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, coeffNatAbsSum5 (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (coeff_l1_norm_mul_le _ _).trans (by rw [coeff_l1_norm_X, coeff_l1_norm_X])
      _ = s := by simp

theorem aeval_generic_linear_form {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (negDotProductMulVar s) =
      -(∑ i, x i * w i) * z := by
  simp [negDotProductMulVar, map_sum]

theorem endpoint_cut_weight_sum_le_two (a L : ℕ) : L + 2 + endpointCutWeight a 1 + endpointCutWeight (a + 2) 1 ≤ L + endpointCutWeight a 2 := by
  simp only [endpointCutWeight, pow_one]
  nlinarith

end DerivativeClosureFromGermBounds

open DerivativeClosureFromGermBounds in
theorem weighted_derivative_of_relation : DerivativeClosureFromGermBounds := by
  intro hMono hEBound4 _ hHeight6 hSelect hInv hFiniteDegreeSteps hCoverCard F _ 𝒢 a X L f v hR hf hWitness
  obtain ⟨hsa, hLimitEq, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have hPowBound8 : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, hQAux, hQNonneg, hPairAux3⟩ := hFiniteDegreeSteps X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have hySimplex : ∀ o, 𝒢.weightedSimplex X (L + 1) (y o) := by
    rintro (_ | i)
    · exact hMono F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (hEBound4 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.weightedSimplex X (L + 1 + endpointCutWeight a 1) (aeval y (pderiv o Q)) := fun o =>
    hHeight6 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard hySimplex (hQAux o)
  have hStageBound : 𝒢.Admissible4 a X (L + 1 + endpointCutWeight a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (small_mono10 hX1 le_rfl (size_mono10 ?_) hs)⟩
    have := endpoint_cut_weight_sum_le_two a L
    rw [endpointCutWeight_zero]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    hSelect F 𝒢 a X (L + 1 + endpointCutWeight a 1) _ hStageBound (hw none) hPairAux3
  have hui : 𝒢.weightedSimplex X (L + 1 + endpointCutWeight a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + endpointCutWeight a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← hCoverCard 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v hQNonneg, mul_assoc, mul_inv_cancel₀ hPairAux3, mul_one]
  have hShiftSimplex : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.weightedSimplex X (L + 2 + endpointCutWeight a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact hMono F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact hMono F 𝒢 X L X _ _ hX1 le_rfl (by omega) (hWitness i)
    · exact hMono F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have hCardCast : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + endpointCutWeight a 1) :=
    (show 3 ≤ size 1 by decide).trans (size_mono10 (by omega))
  have hSqrtBound3 : 𝒢.s ≤ X ^ size (L + 2 + endpointCutWeight a 1) :=
    ((le_size _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := hHeight6 F 𝒢 (a + 2) X (L + 2 + endpointCutWeight a 1) _ _ (negDotProductMulVar 𝒢.s) (by omega)
    (by omega) hX hCardCast hShiftSimplex (small_generic_linear_form hsize hSqrtBound3)
  rw [aeval_generic_linear_form, ← hvf] at key
  exact hMono F 𝒢 X _ X _ _ hX1 le_rfl (endpoint_cut_weight_sum_le_two a L) key

end ArithmeticCore.V.AtlasAssembly
