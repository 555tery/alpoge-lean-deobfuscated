/- Reading edition
Combines a bad prime bound, a parameter choice, the auxiliary construction, direction
independence and a congruence expansion to deduce existence of the weighted auxiliary
polynomial.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem weighted_auxiliary_poly_of_components (hB : BadPrimeHeightBound) (hD : CoprimeDirectionalPairExistence)
    (h2 : NonvanishingAuxiliaryExistence) (hS : DivisibleExpansionChangeDirection) (hE : CertificateWeightBound)
    (h3 : BoundedWittCertificateExpansion) : WeightedAuxiliaryPolyExists := by
  intro a b δ Φ hΦ
  obtain ⟨D, hD0, hDEstimate2, hg⟩ := hB a b δ Φ hΦ
  refine ⟨D, hD0, hDEstimate2, ?_⟩
  intro ν hν p hp hpAux hSizeBound42 x hx
  have hFifth : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hGood : HasGoodReduction3 p a b Φ := hg p hp hpAux (by omega)
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p a b δ Φ hΦ hGood hFifth
  obtain ⟨Q, E, T, hT, hBoundAux4, hiso, hEstimateAux, hind, hNonzero⟩ := h2 p a b δ ν l₁ m₁ Φ x hΦ hGood hν hSizeBound42 hr₁ hd₁ hx
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  refine ⟨copyIndex p a b Q, (E : ℝ) / p, ?_, hE p a b E Q hiso, hNonzero, ?_⟩
  · rw [div_le_iff₀ hpos]
    linarith [mul_comm (p : ℝ) (Real.sqrt (δ * (a + b)) * (ν + 1 / 2) + 1)]
  · exact h3 p a b δ ν E T Φ Q hΦ hGood hν hSizeBound42 hT hBoundAux4 hiso
      (fun l m hr hd => hS p a b δ (p * ν) Φ l₁ m₁ l m Q hΦ hGood hFifth hr₁ hd₁ hr hd hind)

end ArithmeticCore.Roth2.MonicPolynomialData
