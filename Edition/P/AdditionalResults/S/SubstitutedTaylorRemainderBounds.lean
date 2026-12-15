/- Reading edition
Combines coefficient norm and total degree estimates to bound the coordinate difference
power and combined Taylor remainder after substitution by bounded linear polynomials.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.I.IteratedPolynomialDerivationEstimates
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.HomogeneousRatioRelation

open MvPolynomial CyclicIsogenyBounds.G CyclicIsogenyBounds.E

theorem add_norm_degree_bounds (f g : TenVarPoly) : mvPolynomialCoeffNorm (f + g) ≤ mvPolynomialCoeffNorm f + mvPolynomialCoeffNorm g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := polynomial_sum_bounds (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem coeffNorm_neg3 (f : TenVarPoly) : mvPolynomialCoeffNorm (-f) = mvPolynomialCoeffNorm f := by
  unfold mvPolynomialCoeffNorm
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem sub_norm_degree_bounds (f g : TenVarPoly) : mvPolynomialCoeffNorm (f - g) ≤ mvPolynomialCoeffNorm f + mvPolynomialCoeffNorm g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := add_norm_degree_bounds f (-g)
  rw [← sub_eq_add_neg, coeffNorm_neg3, totalDegree_neg] at h
  exact h

theorem pow_bounds (f : TenVarPoly) (n : ℕ) : mvPolynomialCoeffNorm (f ^ n) ≤ mvPolynomialCoeffNorm f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold mvPolynomialCoeffNorm
    rw [show (1 : TenVarPoly) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := polynomial_product_bounds (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem coeff_norm_C_le2 (a : ℤ) : mvPolynomialCoeffNorm (C a : TenVarPoly) ≤ a.natAbs := by
  classical
  unfold mvPolynomialCoeffNorm
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem coeff_norm_X_le (i : Fin 10) : mvPolynomialCoeffNorm (X i : TenVarPoly) ≤ 1 := by
  classical
  unfold mvPolynomialCoeffNorm
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem C_mul_norm_degree_bounds (a : ℤ) (f : TenVarPoly) : mvPolynomialCoeffNorm (C a * f) ≤ a.natAbs * mvPolynomialCoeffNorm f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := polynomial_product_bounds (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (coeff_norm_C_le2 a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem coordinate_difference_bounds : mvPolynomialCoeffNorm firstCoordinateDifference ≤ 2 ∧ firstCoordinateDifference.totalDegree ≤ 1 := by
  unfold firstCoordinateDifference
  have h := sub_norm_degree_bounds (secondBlockVariable 0) (firstBlockVariable 0)
  have h1 := coeff_norm_X_le (Fin.natAdd 5 (0 : Fin 5))
  have h2 := coeff_norm_X_le (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [secondBlockVariable, firstBlockVariable] at *; omega
  · simp [secondBlockVariable, firstBlockVariable, totalDegree_X]

theorem bind_first_coordinates_bounds (g : Y) : mvPolynomialCoeffNorm (bind₁ firstBlockVariable g) ≤ mvPolynomialCoeffNorm g ∧
    (bind₁ firstBlockVariable g).totalDegree ≤ g.totalDegree := by
  have h := polynomial_substitution_bounds (Fin 5) (Fin 10) g firstBlockVariable
  refine ⟨?_, h.2 (fun i => by simp [firstBlockVariable, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => coeff_norm_X_le _)
  simpa using this

theorem sum_bounds {ι : Type} (s : Finset ι) (f : ι → TenVarPoly) (B D : ℕ)
    (hB : ∀ i ∈ s, mvPolynomialCoeffNorm (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    mvPolynomialCoeffNorm (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := polynomial_sum_bounds (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, mvPolynomialCoeffNorm (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def BoxTagIndex (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem coordinate_taylor_remainder_bounds (μ : ℕ) (i : Fin 5) : mvPolynomialCoeffNorm (taylorRemainderPoly μ i) ≤ (μ + 2) * BoxTagIndex μ ∧
    (taylorRemainderPoly μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have hTermBound : ∀ j ∈ Finset.range (μ + 1),
      mvPolynomialCoeffNorm (((μ.factorial / j.factorial : ℕ) : TenVarPoly) * bind₁ firstBlockVariable ((D ℤ)^[j] (X i)) *
        (secondBlockVariable 0 - firstBlockVariable 0) ^ j) ≤ BoxTagIndex μ ∧
      (((μ.factorial / j.factorial : ℕ) : TenVarPoly) * bind₁ firstBlockVariable ((D ℤ)^[j] (X i)) *
        (secondBlockVariable 0 - firstBlockVariable 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have hjLeMu : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := iterated_derivation_bounds j i
    have hY := bind_first_coordinates_bounds ((D ℤ)^[j] (X i))
    have ht := pow_bounds (secondBlockVariable 0 - firstBlockVariable 0) j
    have hPos12 := coordinate_difference_bounds
    simp only [firstCoordinateDifference] at hPos12
    have hC := C_mul_norm_degree_bounds ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ firstBlockVariable ((D ℤ)^[j] (X i)))
    have hm := polynomial_product_bounds (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ firstBlockVariable ((D ℤ)^[j] (X i))) ((secondBlockVariable 0 - firstBlockVariable 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : TenVarPoly) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold BoxTagIndex
      have h1 : mvPolynomialCoeffNorm (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ firstBlockVariable ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) hjLeMu
      have h2 : mvPolynomialCoeffNorm ((secondBlockVariable 0 - firstBlockVariable 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left hPos12.1 j).trans (Nat.pow_le_pow_right (by omega) hjLeMu))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (secondBlockVariable 0 - firstBlockVariable 0).totalDegree ≤ j := by
        have := hPos12.2; nlinarith
      omega
  have hs := sum_bounds (Finset.range (μ + 1)) _ (BoxTagIndex μ) (3 * μ + 1) (fun j hj => (hTermBound j hj).1)
    (fun j hj => (hTermBound j hj).2)
  have hq : mvPolynomialCoeffNorm ((μ.factorial : TenVarPoly) * secondBlockVariable i) ≤ μ ^ μ ∧
      ((μ.factorial : TenVarPoly) * secondBlockVariable i).totalDegree ≤ 1 := by
    have e : (μ.factorial : TenVarPoly) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := C_mul_norm_degree_bounds ((μ.factorial : ℕ) : ℤ) (secondBlockVariable i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [secondBlockVariable, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := coeff_norm_X_le (Fin.natAdd 5 i)
    calc μ.factorial * mvPolynomialCoeffNorm (secondBlockVariable i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := sub_norm_degree_bounds ((μ.factorial : TenVarPoly) * secondBlockVariable i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : TenVarPoly) * bind₁ firstBlockVariable ((D ℤ)^[j] (X i)) *
      (secondBlockVariable 0 - firstBlockVariable 0) ^ j)
  unfold taylorRemainderPoly
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ BoxTagIndex μ := by
    unfold BoxTagIndex
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem combined_taylor_remainder_bounds (μ c : ℕ) : mvPolynomialCoeffNorm (combinedTaylorRemainder μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * BoxTagIndex μ)) ∧
    (combinedTaylorRemainder μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := pow_bounds firstCoordinateDifference (μ + 1)
  have hPos12 := coordinate_difference_bounds
  have h1 := C_mul_norm_degree_bounds (μ.factorial : ℤ) (firstCoordinateDifference ^ (μ + 1))
  have hPowBound34 : mvPolynomialCoeffNorm (C (μ.factorial : ℤ) * firstCoordinateDifference ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * firstCoordinateDifference ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left hPos12.1 _))
    · have := hPos12.2; nlinarith
  have hs := sum_bounds (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i))
    ((c + 1) ^ 3 * ((μ + 2) * BoxTagIndex μ)) (3 * μ + 1) (fun i _ => by
      have h := C_mul_norm_degree_bounds ((c : ℤ) ^ (i.val + 1)) (taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i))
      have hg := coordinate_taylor_remainder_bounds μ (CyclicIsogenyBounds.M.parameterIndex3 i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (C_mul_norm_degree_bounds _ _).2.trans (coordinate_taylor_remainder_bounds μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := add_norm_degree_bounds (C (μ.factorial : ℤ) * firstCoordinateDifference ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * taylorRemainderPoly μ (CyclicIsogenyBounds.M.parameterIndex3 i))
  unfold combinedTaylorRemainder
  exact ⟨h.1.trans (Nat.add_le_add hPowBound34.1 hs.1), h.2.trans (max_le hPowBound34.2 hs.2)⟩

theorem mul_le_two_pow_add3 {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem pow_le_two_pow_mul5 {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem two_pow_bound_mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem combined_remainder_bound_le_two_pow (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * BoxTagIndex (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have hDLeTwoPow : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have hDPowEq : d * d ^ 28 = d ^ 29 := by ring
  have hSqLePow2 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hLinLeSq : 1024 * d ≤ d ^ 2 := by nlinarith
  have hPowLe47 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := pow_le_two_pow_mul5 hDLeTwoPow 28
  have hPowPowLe : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := pow_le_two_pow_mul5 hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← hDPowEq]; ring
  have hHundredLe : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLargePowerBound : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (pow_le_two_pow_mul5 hHundredLe _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← hDPowEq]; ring
  have hTwoPowLe8 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) hPowLe47
  have hTagIndexLe : BoxTagIndex (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold BoxTagIndex
    refine (mul_le_two_pow_add3 (mul_le_two_pow_add3 hPowPowLe hLargePowerBound) hTwoPowLe8).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hAddTwoLe : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have hDPowLe : d ^ 24 ≤ 2 ^ (d * 24) := pow_le_two_pow_mul5 hDLeTwoPow 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (pow_le_two_pow_mul5 h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := two_pow_bound_mono (a := 2) (by norm_num) (by nlinarith)
  have hTripleLe : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * BoxTagIndex (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add3 h3 (mul_le_two_pow_add3 hc1 (mul_le_two_pow_add3 hAddTwoLe hTagIndexLe))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hPowBound34 : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add3 hPowPowLe (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * BoxTagIndex (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add hPowBound34 hTripleLe
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hPowSplit6 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [hPowSplit6]; nlinarith

theorem substituted_taylor_bounds (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → TenVarPoly)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvPolynomialCoeffNorm (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (firstCoordinateDifference ^ finalDegreeBound δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvPolynomialCoeffNorm (bind₁ lam (firstCoordinateDifference ^ finalDegreeBound δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvPolynomialCoeffNorm (bind₁ lam (combinedTaylorRemainder (finalDegreeBound δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := polynomial_substitution_bounds (Fin 10) (Fin 10) (firstCoordinateDifference ^ finalDegreeBound δ) lam
  have hLinear := polynomial_substitution_bounds (Fin 10) (Fin 10) (combinedTaylorRemainder (finalDegreeBound δ) c) lam
  have ht := pow_bounds firstCoordinateDifference (finalDegreeBound δ)
  have hPos12 := coordinate_difference_bounds
  have hFinalDeg := combined_taylor_remainder_bounds (finalDegreeBound δ) c
  have hDegBound := combined_remainder_bound_le_two_pow δ c hδ hc
  unfold finalDegreeBound at *
  have hTotalDegreePow : (firstCoordinateDifference ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := hPos12.2; nlinarith [ht.2]
  have hLamDegLe : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have hPowLe47 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have hPowSplit : δ ^ 31 = δ * δ ^ 30 := by ring
  have hPowSplit6 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have hOneLePow : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 hLamDegLe).trans (hTotalDegreePow.trans hPowLe47), ?_, (hLinear.2 hLamDegLe).trans hFinalDeg.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : mvPolynomialCoeffNorm (firstCoordinateDifference ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left hPos12.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (firstCoordinateDifference ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hTotalDegreePow)
    refine (mul_le_two_pow_add3 h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← hPowSplit6, hPowSplit]
    have hPowMono : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (hLinear.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (combinedTaylorRemainder (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hFinalDeg.2)
    refine (mul_le_two_pow_add3 (hFinalDeg.1.trans hDegBound) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hExpand : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [hPowSplit6]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [hPowSplit, hExpand]; omega

end CyclicIsogenyBounds.X.HomogeneousRatioRelation
