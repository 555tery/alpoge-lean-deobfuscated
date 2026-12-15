/- Reading edition
Combines growth inequalities, Nullstellensatz certificate estimates, and monotonicity of
auxiliary polynomial bounds to control exceptional relations after a forward growth step.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements
public import P.Vojta.I.IntegerPolynomialBoundProperties
public import P.Arithmetic.L.LogDerivativeQuotientSizeBounds
public import P.Arithmetic.M.MatchedTangentDirectionsFromLocalBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2 ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.MatchedTangentDirections

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem add_pow_hundred_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem add_two_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := add_pow_hundred_le_growth hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem thousand_le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := add_pow_hundred_le_growth hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem le_growth_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := add_two_le_growth hG b; omega).trans (le_growth_iterate hG k (G b))

theorem iterate_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (le_growth_iterate h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem growth_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (b : ℕ) : G b ≤ G' b :=
  iterate_le_forward_growth h (i := 1) (by norm_num) b

theorem pow_le_two_pow_mul (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem add_four_le_add_two_sq (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem add_le_mul_of_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem triple_iterate_add_pow_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := add_four_le_add_two_sq _
  have h1 := add_pow_hundred_le_growth h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := iterate_le_forward_growth h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem certificate_bound_le_two_pow_quartic (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    HeightGrowth.certificateBound M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold HeightGrowth.certificateBound
  refine (pow_le_two_pow_mul _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem exceptional_bound_le_two_pow_forward {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) :
    HeightGrowth.exceptionalRelationBound2 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with hMDef
  set Q := a + M + 4 with hQDef
  have hM : 1000 ≤ M := thousand_le_iterate h.1 _
  have hQBound14 : Q ^ 8 ≤ G' g := triple_iterate_add_pow_le_forward_growth h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hQBound14)
  have hCertLe := certificate_bound_le_two_pow_quartic M Q (by omega)
  have hTwoLeS : 2 ≤ HeightGrowth.certificateBound M M := by
    unfold HeightGrowth.certificateBound
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have hPowLe57 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hQPowBound : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := hPowLe57
  have hbase : HeightGrowth.certificateBound M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc HeightGrowth.certificateBound M M + (M + 1) + 3 ≤ HeightGrowth.certificateBound M M * (M + 4) := by
          have := add_le_mul_of_two_le hTwoLeS (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul hCertLe Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold HeightGrowth.exceptionalRelationBound2
  conv_lhs => unfold HeightGrowth.certificateBound
  calc (HeightGrowth.certificateBound M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) hQPowBound

theorem certificate_bound_le_two_pow_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((HeightGrowth.certificateBound (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      HeightGrowth.certificateBound (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have hGLeG3 : G g ≤ G (G (G g)) := le_growth_iterate h.1 2 (G g)
  have hG2LeG3 : G (G g) ≤ G (G (G g)) := le_growth_iterate h.1 1 (G (G g))
  have hQBound14 := triple_iterate_add_pow_le_forward_growth h g
  set M := G (G (G g)) with hMDef
  set Q := a + M + 4 with hQDef
  have hM : 1000 ≤ M := thousand_le_iterate h.1 _
  set certBound := HeightGrowth.certificateBound M M with hSDef4
  have hCertLe : certBound ≤ 2 ^ (8 * Q ^ 4) := certificate_bound_le_two_pow_quartic M Q (by omega)
  have hQBound : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hOneLeQ : 1 ≤ Q := by omega
  have hQSqLe : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hOneLeQ (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hOneLeQ (by norm_num)
  have hQLeQ5 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have hThirteenLe : 13 ≤ Q ^ 5 := by omega
  have hPowLe57 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : certBound ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc certBound ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left hCertLe M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hOneLeQ hQBound
      _ ≤ 2 ^ (Q * Q) := pow_le_two_pow_mul Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : certBound ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have hTwoPowEq : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have hSixPowBound : (certBound ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : certBound ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left hCertLe 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with hEDef16
  have hP : (certBound ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * certBound ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul hSixPowBound h3) hsq
      _ = 2 ^ E := by rw [hEDef16, pow_add, pow_add]
  have h1P : 1 + (certBound ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * certBound ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have hGLeTwoPow : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have hQELe : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [hEDef16]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul hGLeTwoPow h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hQELe

theorem quadratic_base_le_power {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := add_pow_hundred_le_growth h.1 (G g)
  have h2 : G (G g) ≤ G' g := iterate_le_forward_growth h (i := 2) (by norm_num) g
  have hG := thousand_le_iterate h.1 g
  have hmrLeA : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with huEq
  have hu5Le : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := hu5Le.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := hu5Le.trans (h1.trans h2)

theorem has_small_aux_polynomial_mono8 {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : HasBoundedRelation e R t) : HasBoundedRelation e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem exceptional_mono {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem size_mono25 (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.Size2 ρ g) : 𝒮.Size2 ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), UnivariateCoefficientBound g q → UnivariateCoefficientBound g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => PolynomialBoundProperties.polynomial_bound_mono hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => PolynomialBoundProperties.polynomial_bound_mono hg (hρ i)⟩

theorem quot_of_size_of_comp2 {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : QuotOfSize2 g (w ∘ f) v) : QuotOfSize2 g w v := by
  obtain ⟨p, q, hp, hq, hPQ, heq⟩ := h
  refine ⟨rename f p, rename f q, PolynomialBoundProperties.bounded_rename25 hp f, PolynomialBoundProperties.bounded_rename25 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem ht_nonneg (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.QuotientSizeBounds2
  ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.AuxiliaryOrTangentAlternative.MatchedTangentDirections

theorem auxiliary_alternative_holds : ScaledPointBound := by
  intro hT hS hSpanAux a G G' hOcticSplit hDichotomy hGinW hScale hSumAux σ _ _ r 𝓛 g x V A ha hρ hsize hApprox
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := add_two_le_growth hOcticSplit.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hSPos : 1 ≤ 𝓛.height2 := by
    unfold RationalPolynomialData.height2
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (𝓛.c k)]
  have hgg : G g ≤ G' g := growth_le_forward_growth hOcticSplit g
  have hGLeTwoPowReal : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases hDichotomy σ r 𝓛 g x V A ρ ha' hρ hsize hApprox with hrel | ⟨γ, _, 𝒮, c, ϑ, hCard22, hc, hValEq14, hreg, hRecon, hq,
    hCoordAux7, hlast⟩
  · exact Or.inr (Or.inl (has_small_aux_polynomial_mono8 hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with htDef
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have hGMono : Monotone G := hOcticSplit.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hSG2 : 𝒮.Size2 ρ (G (G g)) := size_mono25 𝒮 ρ h1 hCard22
  obtain ⟨κ, _, V', hVPrimeSpec, hV'⟩ := hSumAux γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' hCard22
  obtain ⟨ι, κ₂, _, _, Y, hι, hYSpec, hY⟩ := hScale γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl hSG2
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have hCardLe : card (γ ⊕ Bool) ≤ m := by
    have := hCard22.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' hCardLe hι (fun i => PolynomialBoundProperties.polynomial_bound_mono h2 (hVPrimeSpec i))
    (fun i => PolynomialBoundProperties.bounded_rename25 (hYSpec i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hSpecLeft, hSpecRight⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, hRatePos, hw⟩ := hGinW γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' hCard22 hvalid hSpecLeft (by rw [hSpecRight]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ hRatePos hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨hValEq14, hreg, by
    show 𝒮.coord2 c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hRecon]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hRel18 | ⟨hWitness14, hEval38⟩
  · left
    refine exceptional_mono (exceptional_bound_le_two_pow_forward hOcticSplit g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hRel18
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have hAlgClosure : HeightGrowth.HasCommonZeroAt Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨hWitness14, fun i => ?_⟩
    have := hEval38 i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, ratAlgebra, wittVarsMapped, hHomogenizeMonic, hESize, hP2⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => hYSpec i) hAlgClosure
  obtain rfl : ratAlgebra = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, hRatePos, hw, hzy, hzyRest⟩ := (hY E (algebraMap ℚ E ∘ c)).2 wittVarsMapped hP2
  classical
  set certBound := HeightGrowth.certificateBound m m
  set N := certBound ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (certBound : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.height2) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.height2) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.height2) := by simp
      _ ≤ G g * (G g * 𝓛.height2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hCard22.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hCertLe : 1 ≤ certBound := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (certBound : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hCertLe)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => ht_nonneg (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, hFirst, hLogLt, hApproxPoint, hDSpanBot, hApproxReg⟩ := hSpanAux γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image wittVarsMapped) z q t₀ hRatePos hw (hHomogenizeMonic.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => hESize l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using hzyRest b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * certBound ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    certificate_bound_le_two_pow_forward_growth hOcticSplit g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * certBound ^ 3 * (1 + G g ^ 2) with hKDef7
  have hHDef2 : h = (certBound : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N certBound
  have hOneLeG : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.height2 := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.height2 := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * certBound ^ 3 * (1 + ∑ j, ht (c j)) := by rw [hHDef2]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * certBound ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.height2) := by gcongr
      _ = K * 𝓛.height2 := by rw [hKDef7]; push_cast; ring
  have hScaledNonneg : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height2 := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.height2 ≤ G g * (1 + K) * 𝓛.height2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.height2 ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.height2 :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ hRatePos _ hApproxPoint hw.2.1 hDSpanBot with hrel | hAdmissible51
  · refine Or.inr (Or.inl (has_small_aux_polynomial_mono8 hgg ?_ hrel))
    rw [abs_of_nonneg hScaledNonneg]
    calc (G g : ℝ) * (𝓛.height2 + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.height2 + K * 𝓛.height2) := by gcongr
      _ = G g * (1 + K) * 𝓛.height2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (quadratic_base_le_power hOcticSplit g (card γ) (card σ) r 𝓛.s hCard22.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans hGLeTwoPowReal
    · exact (hApproxPoint b k).trans hΛ
  · intro b l
    refine quot_of_size_mono (quadratic_base_le_power hOcticSplit g (card γ) (card σ) r 𝓛.s hCard22.1 hs ha).1 ?_
    refine quot_of_size_scaled_log_deriv 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) hCard22.2.1 hCard22.2.2.1 (hCard22.2.2.2.1 l)
      (quot_of_size_of_comp2 (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact matched_generated_of_local_bounds 𝓛 x V A hApprox ρ hρ 𝒮 c ϑ hRecon hCoordAux7 z' m₀ m₁ h0 hFirst _ (hLogLt.trans hΛ) hAdmissible51
      (hApproxReg t ϑ hreg)

end ArithmeticCore.V.FourPointHypotheses
