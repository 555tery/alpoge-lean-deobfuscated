/- Reading edition
Combines support cardinality and coefficient estimates with an assumed algebraic relation
over the base field to obtain a bounded difference relation.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.FrameReductionBounds

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

lemma coeff_norm_neg5 (f : TenVarPoly) : mvPolynomialCoeffNorm (-f) = mvPolynomialCoeffNorm f := by
  unfold mvPolynomialCoeffNorm
  rw [support_neg]
  exact Finset.sum_congr rfl (fun m _ => by rw [coeff_neg, Int.natAbs_neg])

lemma support_card_le_of_degree_sum_le (f : TenVarPoly) (D : ℕ) (hD : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ 10 := by
  classical
  have hT : (Fintype.piFinset (fun _ : Fin 10 => Finset.range (D + 1))).card = (D + 1) ^ 10 := by
    simp
  rw [← hT]
  apply Finset.card_le_card_of_injOn (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ))
  · intro m hm
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 := monomial_le_degreeOf i hm
    have h2 := degreeOf_le_totalDegree f i
    omega
  · intro a _ b _ h
    exact DFunLike.coe_injective h

lemma coeff_norm_le_card_mul_bound (f : TenVarPoly) (B : ℕ) (hB : ∀ mon, |f.coeff mon| ≤ (B : ℤ)) :
    mvPolynomialCoeffNorm f ≤ f.support.card * B := by
  unfold mvPolynomialCoeffNorm
  have := Finset.sum_le_card_nsmul f.support (fun m => (f.coeff m).natAbs) B (fun m _ => by
    have h := hB m
    have : ((f.coeff m).natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this)
  simpa using this

lemma difference_norm_bound_le_two_pow (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 + 1) ^ 10 * eliminationHeightBound2 z δ 1 (δ ^ 2 + 1) ≤ 2 ^ (δ ^ 312) := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have hk : eliminationOrder δ + 1 ≤ δ ^ 14 := by
    unfold eliminationOrder rho2
    have h4 : 11 ^ 10 + 1 ≤ δ ^ 4 := by
      have : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
      have h5 : 11 ^ 10 + 1 ≤ 1024 ^ 4 := by norm_num
      omega
    have hOneLeDeltaPow : 1 ≤ δ ^ 10 := Nat.one_le_pow _ _ (by omega)
    calc 11 ^ 10 * δ ^ 10 + 1 ≤ 11 ^ 10 * δ ^ 10 + δ ^ 10 := by omega
      _ = (11 ^ 10 + 1) * δ ^ 10 := by ring
      _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h4
      _ = δ ^ 14 := by ring
  have hDeltaPow2 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
    calc δ ^ 14 + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
      _ = 2 * δ ^ 14 := by ring
      _ ≤ δ * δ ^ 14 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 15 := by ring
  have hAuxLeDeltaPow : eliminationUnknownCount z δ 1 ≤ δ ^ 155 := by
    unfold eliminationUnknownCount
    rw [mul_one, mul_one]
    have ha : (eliminationOrder δ + 1) ^ z * (eliminationOrder δ + 1) ≤ δ ^ 154 := by
      calc (eliminationOrder δ + 1) ^ z * (eliminationOrder δ + 1) = (eliminationOrder δ + 1) ^ (z + 1) := by ring
        _ ≤ (eliminationOrder δ + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (δ ^ 14) ^ 11 := Nat.pow_le_pow_left hk 11
        _ = δ ^ 154 := by ring
    have hb : 10 * (δ ^ 14 + 1) ^ 10 ≤ δ ^ 154 := by
      calc 10 * (δ ^ 14 + 1) ^ 10 ≤ δ * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hDeltaPow2 10)
        _ = δ ^ 151 := by ring
        _ ≤ δ ^ 154 := hp _ _ (by norm_num)
    calc _ ≤ δ ^ 154 + δ ^ 154 := Nat.add_le_add ha hb
      _ = 2 * δ ^ 154 := by ring
      _ ≤ δ * δ ^ 154 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 155 := by ring
  have hProductLeDeltaPow : 2 * ((δ ^ 2 + 1) * eliminationOrder δ) ≤ δ ^ 155 := by
    have hk' : eliminationOrder δ ≤ δ ^ 14 := by omega
    have h3 : δ ^ 2 + 1 ≤ δ ^ 3 := by
      have : 2 ≤ δ ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
      calc δ ^ 2 + 1 ≤ δ ^ 2 + δ ^ 2 := by omega
        _ = 2 * δ ^ 2 := by ring
        _ ≤ δ * δ ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = δ ^ 3 := by ring
    calc 2 * ((δ ^ 2 + 1) * eliminationOrder δ) ≤ δ * (δ ^ 3 * δ ^ 14) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul h3 hk')
      _ = δ ^ 18 := by ring
      _ ≤ δ ^ 155 := hp _ _ (by norm_num)
  have hE : eliminationUnknownCount z δ 1 * (2 * ((δ ^ 2 + 1) * eliminationOrder δ) + eliminationUnknownCount z δ 1) ≤ δ ^ 311 := by
    calc _ ≤ δ ^ 155 * (δ ^ 155 + δ ^ 155) := Nat.mul_le_mul hAuxLeDeltaPow (Nat.add_le_add hProductLeDeltaPow hAuxLeDeltaPow)
      _ = δ ^ 155 * (2 * δ ^ 155) := by ring
      _ ≤ δ ^ 155 * (δ * δ ^ 155) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = δ ^ 311 := by ring
  have hcard : (δ ^ 14 + 1) ^ 10 ≤ 2 ^ (150 * δ) := by
    calc (δ ^ 14 + 1) ^ 10 ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_left hDeltaPow2 10
      _ = δ ^ 150 := by ring
      _ ≤ (2 ^ δ) ^ 150 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 150
      _ = 2 ^ (150 * δ) := by rw [← pow_mul, mul_comm]
  have hfin : 150 * δ + δ ^ 311 ≤ δ ^ 312 := by
    have : 150 * δ ≤ δ ^ 311 := by
      calc 150 * δ ≤ δ * δ := Nat.mul_le_mul_right _ (by omega)
        _ = δ ^ 2 := by ring
        _ ≤ δ ^ 311 := hp _ _ (by norm_num)
    calc 150 * δ + δ ^ 311 ≤ δ ^ 311 + δ ^ 311 := by omega
      _ = 2 * δ ^ 311 := by ring
      _ ≤ δ * δ ^ 311 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 312 := by ring
  unfold eliminationHeightBound2
  calc (δ ^ 14 + 1) ^ 10 * 2 ^ (eliminationUnknownCount z δ 1 * (2 * ((δ ^ 2 + 1) * eliminationOrder δ) + eliminationUnknownCount z δ 1))
      ≤ 2 ^ (150 * δ) * 2 ^ (δ ^ 311) :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) hE)
    _ = 2 ^ (150 * δ + δ ^ 311) := by rw [pow_add]
    _ ≤ 2 ^ (δ ^ 312) := Nat.pow_le_pow_right (by norm_num) hfin

end CyclicIsogenyBounds.X.FrameReductionBounds

namespace CyclicIsogenyBounds.X

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem bounded_difference_of_base_relation (hDecomp26 : AlgebraicRelationOverBase) : BoundedDifferenceRelation := by
  intro F _ _ y q ht z δ ξ lam mu m hδ hS baseField _ _ η hG
  classical
  obtain ⟨hz, ⟨hl, _, _, _⟩, hx, hT, _⟩ := hS
  set v : TenVarPoly := lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5)) with hWitness
  have hvt : aeval η v = firstCoordGap lam η := by
    rw [hWitness, map_sub]; rfl
  have hTotalDegreeLeOne : v.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (hl _).1.totalDegree_le
    · exact (hl _).1.totalDegree_le
  have hVBound : mvPolynomialCoeffNorm v ≤ 2 ^ (δ ^ 2 + 1) := by
    rw [hWitness, sub_eq_add_neg]
    refine (CyclicIsogenyBounds.G.Bounds20.coeffNorm_add_le9 _ _).trans ?_
    rw [FrameReductionBounds.coeff_norm_neg5, pow_succ, mul_two]
    exact Nat.add_le_add (hl _).2 (hl _).2
  have hAevalNeZero : aeval η v ≠ 0 := by
    intro h0
    have h1 : aeval η (MvPolynomial.map (algebraMap ℤ ℚ) v) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := hG.2.2.2.2.2.2 _ h1
    rw [aeval_map_algebraMap, hWitness, map_sub, hx, hx] at h2
    apply ht
    have e1 : jInvariantFromQR y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : jInvariantFromQR y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [e1, e2] at h2
    exact h2
  obtain ⟨b, hBSpec, hBBound, hsum⟩ := hDecomp26 F baseField z δ 1 (δ ^ 2 + 1) ξ m η v hz hδ le_rfl (by omega) hT hG
    hTotalDegreeLeOne hVBound hAevalNeZero
  set N : Polynomial TenVarPoly := ∑ i : Fin (eliminationOrder δ + 1), Polynomial.monomial i.val (b i) with hN
  have hcoeff : ∀ n : ℕ, N.coeff n = if h : n < eliminationOrder δ + 1 then b ⟨n, h⟩ else 0 := by
    intro n
    rw [hN, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e; apply hi; exact Fin.ext e
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro e; apply h; rw [← e]; exact i.isLt
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff 0, dif_pos (by omega)]; exact hBSpec
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hcoeff n, dif_neg]
    have : eliminationOrder δ < n := by exact_mod_cast hn
    omega
  · intro n
    rw [hcoeff n]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := hBBound ⟨n, h⟩
      refine ⟨h1, by simpa using h2, ?_⟩
      refine (FrameReductionBounds.coeff_norm_le_card_mul_bound _ _ h3).trans ?_
      refine le_trans (Nat.mul_le_mul_right _ (FrameReductionBounds.support_card_le_of_degree_sum_le _ (δ ^ 14) (by simpa using h2))) ?_
      exact FrameReductionBounds.difference_norm_bound_le_two_pow z δ hz hδ
    · refine ⟨by simp, by simp, ?_⟩
      simp [mvPolynomialCoeffNorm]
  · rw [hN, Polynomial.map_sum, Polynomial.eval_finsetSum, ← hvt]
    rw [← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    rfl

end CyclicIsogenyBounds.X
