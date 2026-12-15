/- Reading edition
Combines algebraic, shortness and specialization estimates with elementary power and
factorial bounds to control the resulting arithmetic construction at the next growth
level.
-/

import P.ExplicitBounds.N.NumberFieldVanishingReduction
import P.ExplicitBounds.S.SpecializationAndIntegralHeightBounds

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem add_le_pow_max_succ2 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem le_pow_of_le_eight_mul_pow {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem mul_le_pow_add_of_le_pow {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem pow_le_pow_mul_of_le_pow2 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem self_le_pow_self2 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem le_pow_of_le_pow_of_le {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem factorial_le_pow_square {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (self_le_pow_self2 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem le_growth_of_le_bounded_pow {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem self_lt_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) : x < G x :=
  le_growth_of_le_bounded_pow hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem parameter_sum_le_shifted_power {a z d k b a' κ E m shortBound c₀ N₂ Gg growthSum growthX W₀ degreeBound10 T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (hShortLe : shortBound ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (hGgLe : Gg ≤ z) (hGrowthSumLe : growthSum ≤ z)
    (hGX : growthX ≤ z) (hMonic10 : W₀ = κ * k + shortBound + 2) (hDegreeBoundEq : degreeBound10 = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * degreeBound10 + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (hSZeroEq : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * growthSum + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * degreeBound10 + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (shortBound + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * growthX) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have hLePowOne : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => le_pow_of_le_pow_of_le hy1 h hij
  have hGrowthD := hLePowOne d (by omega)
  have hGrowthK := hLePowOne k (by omega)
  have hGrowthKSucc := hLePowOne (k + 1) (by omega)
  have hbz := hLePowOne b (by omega)
  have hGrowthA := hLePowOne a' (by omega)
  have hGrowthKappa := hLePowOne κ (by omega)
  have hGrowthE := hLePowOne E (by omega)
  have hGrowthM := hLePowOne m (by omega)
  have hGrowthSmul := hLePowOne shortBound (by omega)
  have hGrowthCZero := hLePowOne c₀ (by omega)
  have hGrowthNTwo := hLePowOne N₂ (by omega)
  have hGrowthGg := hLePowOne Gg (by omega)
  have hGrowthAux := hLePowOne growthSum (by omega)
  have hGrowthOther := hLePowOne growthX (by omega)
  have hGrowthTwo := hLePowOne 2 (by omega)
  have hGrowthFour := hLePowOne 4 (by omega)
  have hGrowthEight := hLePowOne 8 (by omega)
  have hGrowthOne := hLePowOne 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add_of_le_pow hGrowthKappa hGrowthK) 2 (by norm_num)
    have h2 := up hGrowthSmul 2 (by norm_num)
    have h3 := up hGrowthTwo 2 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 2 (by omega) (by rw [hMonic10]; linarith)
  have hP : degreeBound10 ≤ (z + 2) ^ 5 := by
    have h1 := up (mul_le_pow_add_of_le_pow hGrowthGg hGrowthKSucc) 2 (by norm_num)
    have h2 := up (mul_le_pow_add_of_le_pow hGrowthTwo hGrowthD) 2 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 2 (by omega) (by rw [hDegreeBoundEq]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := le_pow_of_le_eight_mul_pow hy 1 (by omega) (by linarith)
  have hTLePow : T ≤ (z + 2) ^ 12 := by
    have h1 := up hGrowthK 9 (by norm_num)
    have h2 := up (mul_le_pow_add_of_le_pow hbz hGrowthK) 9 (by norm_num)
    have h3 := up (mul_le_pow_add_of_le_pow hD1 hP) 9 (by norm_num)
    have h4 := up (mul_le_pow_add_of_le_pow hGrowthTwo hW) 9 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 9 (by omega) (by rw [hT]; linarith)
  have hALePow : A ≤ (z + 2) ^ 16 := by
    have h1 := up (mul_le_pow_add_of_le_pow hGrowthCZero hTLePow) 13 (by norm_num)
    have h2 := up hGrowthOne 13 (by norm_num)
    have h3 := up (mul_le_pow_add_of_le_pow hGrowthA hW) 13 (by norm_num)
    have h4 := up (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow hGrowthD hGrowthA) hW) 13 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow hGrowthFour hW) hGrowthD) 7 (by norm_num)
    have h2 := up hGrowthOne 7 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 7 (by omega) (by linarith)
  have hSZeroLePow : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [hSZeroEq]
    exact up (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow hGrowthFour hGrowthD) hALePow)
        (pow_le_pow_mul_of_le_pow2 hV a))
      _ (by omega)
  have hSZeroAddDLePow : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up hGrowthD (18 + 10 * a) (by omega)
    have h3 := up hGrowthTwo (18 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (18 + 10 * a) (by omega) (by linarith)
  have hKAddTLePow : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up hGrowthK 12 (by norm_num)
    have h2 := up hGrowthTwo 12 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 12 (by omega) (by linarith)
  have hKSumLePow : k + d * (2 * degreeBound10 + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have hWSumLePow : 2 * degreeBound10 + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (mul_le_pow_add_of_le_pow hGrowthTwo hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (mul_le_pow_add_of_le_pow hGrowthM hW) 6 (by norm_num)
      have h4 := up hGrowthOne 6 (by norm_num)
      exact le_pow_of_le_eight_mul_pow hy 6 (by omega) (by linarith)
    have h1 := up (mul_le_pow_add_of_le_pow hGrowthD hWSumLePow) 13 (by norm_num)
    have h2 := up hGrowthK 13 (by norm_num)
    have h3 := up (mul_le_pow_add_of_le_pow hGrowthM hGrowthM) 13 (by norm_num)
    exact le_pow_of_le_eight_mul_pow hy 13 (by omega) (by linarith)
  have hMLePow : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (mul_le_pow_add_of_le_pow hSZeroAddDLePow hGrowthAux) (22 + 10 * a) (by omega)
    have h2 := up hKAddTLePow (22 + 10 * a) (by omega)
    have h3 := up hSZeroAddDLePow (22 + 10 * a) (by omega)
    have h4 := up hGrowthNTwo (22 + 10 * a) (by omega)
    have h5 := up hKSumLePow (22 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (hLePowOne 3 (by omega)) (25 + 10 * a) (by omega)
    exact le_pow_of_le_eight_mul_pow hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (mul_le_pow_add_of_le_pow hM3 hGrowthOther) (29 + 10 * a) (by omega)
  have h2 := up hGrowthFour (29 + 10 * a) (by omega)
  have h3 := up hGrowthOne (29 + 10 * a) (by omega)
  have h4 := up (hLePowOne (shortBound + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow hGrowthEight hGrowthE) (pow_le_pow_mul_of_le_pow2 hGrowthD 2))
    (29 + 10 * a) (by omega)
  have hGrowthEstimate5 := up (hLePowOne (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (hLePowOne 3 (by omega)) (29 + 10 * a) (by omega)
  exact le_pow_of_le_eight_mul_pow hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem arithmetic_bounds_of_forward_step : vanishingToExplicitIndependence := by
  intro a G G' hMono hLt wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ hSigmaEq hn hsize hden hnum hr₁
  classical
  have hF : AdmissibleGrowth a G := hMono.1
  have hlt : ∀ x, x < G x := self_lt_growth hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with hrEq2
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hrEq2, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) with hm
  have hMLeKappaPow : m ≤ (κ + 1) ^ Fintype.card σ := EffectiveChain.HomogeneousIndices.card_exponents_of_degree_le σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have hCZeroLeG : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set shortBound : ℕ := G (d + m) with hShortLe
  have hShortChooseLe : (short d (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).choose ≤ shortBound :=
    (short d (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + shortBound + 2 with hMonic10
  set degreeBound10 : ℕ := G g * (k + 1) + 2 * d with hDegreeBoundEq
  set T : ℕ := k + b * k + (d + 1 + E) * degreeBound10 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have hGammaGrowth : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    EffectiveChain.HomogeneousIndices.weighted_geom_sum_le_quarter_mul_term A W₀ d (Q + 1) hr
  set gammaSum : ℕ := ∑ j ∈ Finset.range d, Γ j with hGammaSumLe
  set K₁ : ℕ := k + d * (2 * degreeBound10 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + gammaSum) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + gammaSum + N₂ + K₁ with hk'
  have hKPrimePos : 0 < k' := by omega
  set ρ' := (wide d (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ))
    (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
        (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) n (d + 1) k' hn hKPrimePos).choose with hRhoBound2
  have hWideSpec := (wide d (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ
      κ))
    (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
        (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) n (d + 1) k' hn hKPrimePos).choose_spec.1
  set X : ℕ := d + Fintype.card (PeriodBounds.QuotientAndDeterminantSizeBounds.AuxiliaryGraphVariable α β
      (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ) ×
        (EffectiveChain.HomogeneousIndices.ExponentsOfDegree σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (shortBound + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have hRLeGPow : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have hLeASq : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have hCardSigmaLeA : Fintype.card σ ≤ a := by omega
    have hGLeGApply : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have hMLeGPow : m ≤ (g + 2) ^ a := hMLeKappaPow.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hCardSigmaLeA))
    have hm1 : m ≤ G g := le_growth_of_le_bounded_pow hF hMLeGPow (hLeASq _ (by omega))
    have hdm : d + m ≤ G g :=
      le_growth_of_le_bounded_pow hF (add_le_pow_max_succ2 (by omega) (hda.trans (self_le_pow_self2 (by omega) a)) hMLeGPow)
        (hLeASq _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      le_growth_of_le_bounded_pow hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (hLeASq _ (by omega))
    have hSmulLeGG : shortBound ≤ G (G g) := hmono hdm
    have hCZeroLeGG : c₀ ≤ G (G g) := hCZeroLeG.trans (hmono hy0)
    have hGrowthSumLe : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have hNTwoLeGG : N₂ ≤ G (G g) :=
      hmono (le_growth_of_le_bounded_pow hF (c := 1) (by rw [pow_one]; omega) (hLeASq _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine le_growth_of_le_bounded_pow hF (Z := G g) (c := 3) ?_ (hLeASq _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have hDLeG : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, hDLeG, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have hHundredLeZ : 100 ≤ z := le_growth_of_le_bounded_pow hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (hLeASq _ (by omega))
    obtain ⟨S₀, hSZeroEq⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * degreeBound10 + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, hEThreeEq⟩ : ∃ e, e = 4 + 1 + (shortBound + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have hEThreeAddLePow : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [hEThreeEq]
      exact parameter_sum_le_shifted_power hHundredLeZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX hMonic10 hDegreeBoundEq hT hA hSZeroEq hM
    have hGZLeGPrime : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (hMono.2 g)
    have hfin : e₃ + 3 ≤ G' g := (le_growth_of_le_bounded_pow hF hEThreeAddLePow (hLeASq _ (by omega))).trans hGZLeGPrime
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have hQSuccLePowOne : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have hGammaSumLe : gammaSum ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have hGammaLe : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc gammaSum ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => hGammaLe j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hSZeroEq]
            ring
    have he₁ : gammaSum + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := hGammaSumLe.trans (mul_le_pow_add_of_le_pow (self_le_pow_self2 hB S₀) (pow_le_pow_mul_of_le_pow2 hQSuccLePowOne (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact le_pow_of_le_pow_of_le hB1 (add_le_pow_max_succ2 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (hLt (d + g + n + k + b + a' + κ + E) gammaSum).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * degreeBound10 + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * degreeBound10 + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * degreeBound10 + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (mul_le_pow_add_of_le_pow (self_le_pow_self2 hB _) (factorial_le_pow_square hB m))
    have hKPrimeAddLePow : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := le_pow_of_le_pow_of_le (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := le_pow_of_le_pow_of_le (j := M) hB1 (self_le_pow_self2 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := le_pow_of_le_pow_of_le hB1 he₁ hM2
      have h4 := le_pow_of_le_pow_of_le (j := M) hB1 (self_le_pow_self2 hB N₂) (by rw [hM]; omega)
      have h5 := le_pow_of_le_pow_of_le (j := M) hB1 hK (by rw [hM]; omega)
      have hGrowthEstimate5 := le_pow_of_le_pow_of_le (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact le_pow_of_le_eight_mul_pow hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, hGrowthEstimate5])
    have hRLeEThreePow : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := le_pow_of_le_pow_of_le (j := e₃) hB1 (mul_le_pow_add_of_le_pow (mul_le_pow_add_of_le_pow
          (self_le_pow_self2 hB 4) hQSuccLePowOne)
        (self_le_pow_self2 hB (shortBound + 1))) (by rw [hEThreeEq]; omega)
      have h2 := le_pow_of_le_pow_of_le (j := e₃) hB1 (self_le_pow_self2 hB (8 * E * d ^ 2 + 1))
        (by rw [hEThreeEq]; omega)
      have h3 := le_pow_of_le_pow_of_le (j := e₃) hB1 (mul_le_pow_add_of_le_pow (self_le_pow_self2 hB (N₂ + 1))
        (pow_le_pow_mul_of_le_pow2 hKPrimeAddLePow (G X))) (by rw [hEThreeEq]; omega)
      exact le_pow_of_le_eight_mul_pow hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact hRLeEThreePow.trans (Nat.pow_le_pow_right hB1 hfin)
  have hRNatPos : 0 < R := by rw [hR]; positivity
  have hRRealPos : (0 : ℝ) < R := Nat.cast_pos.mpr hRNatPos
  have hRRealEq : (R : ℝ) = 4 * (Q + 1) * (shortBound + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have hKPrimeAddNonneg : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have hRhoPrimePos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideSpec) (pow_nonneg hKPrimeAddNonneg _)
  set ρ : ℝ := 1 / R with hρ
  have hRhoPos : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr hRRealPos
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (shortBound + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have hNTwoMulPowNonneg : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg hKPrimeAddNonneg _)
  have hRhoLeOne : ρ ≤ 1 := by
    rw [hρ, div_le_one hRRealPos, hRRealEq]
    linarith
  have hRhoLeRDiv : ρ ≤ r / (4 * (shortBound + 1)) := by
    rw [hρ, div_le_div_iff₀ hRRealPos (by positivity), one_mul]
    have hQMulLeR : (4 * (Q + 1) * (shortBound + 1) : ℝ) ≤ R := by rw [hRRealEq]; linarith
    have h1 : r * (4 * (Q + 1) * (shortBound + 1)) ≤ r * R := mul_le_mul_of_nonneg_left hQMulLeR hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (shortBound + 1))
    linarith
  have hRhoLeInv : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hRRealEq]
    linarith
  have hRhoLeRhoPrimeDiv : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hRRealPos (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [hRRealEq]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hRhoPrimePos.le
    have h3 := mul_le_mul_of_nonneg_left hWideSpec (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, number_field_vanishing_of_bounds PeriodBounds.QuotientAndDeterminantSizeBounds.exists_ideal_element_approx_logs hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) hShortChooseLe
    hMonic10 hDegreeBoundEq hT hA hGammaGrowth hK₁ le_rfl hKPrimePos hRhoPos hRhoLeOne hRhoLeRDiv hRhoLeInv hRhoLeRhoPrimeDiv⟩
  rw [hρ, mul_one_div, le_div_iff₀ hRRealPos, one_mul]
  exact_mod_cast hRLeGPow

end ArithBounds.ProjectiveEstimates.OrderedLevels
