/- Reading edition
Proves J^(m/20) = (J^(1/20))^m and that Witt representations stay valid under larger error
and mass parameters. Assembles a three-term bound for a transvection between distinct
indices with explicit powers of J.
-/

import P.Arithmetic.W.WindowWeightInterpolationData
import P.Arithmetic.F.FrobeniusParametersAndExceptionalPrimes

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.QuantitativeTransfer
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem rpow_div_twenty_eq_pow2 {J : ℝ} (hIndexJ : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hIndexJ]; congr 1; ring

theorem witt_representation_mono {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : FrobeniusData d n)
    {Z : σ → IntegerObservable} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : IsWittRepresentation S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : IsWittRepresentation S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hPSpec E hE => (hq P hP hPSpec E hE).trans he⟩

theorem exists_transvection_witt_representation {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : ParameterSet S b J t) (hB : ContainsSpecialLinear2 n b C S.c₀ J t) (hXNonneg21 : 0 ≤ X) (hXLe9 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hkReal : 0 < k) (hkLe8 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (htSpec : ht s ≤ J ^ (3 / 2 : ℝ))
    (hLogSum5 : mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.eval2 s) ≤ F.UpperStack S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      IsWittRepresentation S (transvectionElem Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.eval2 s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j))
          + S.rhoRight2 k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.UpperStack S / S.η + 2 * (k + 1) * T)) :
    F.UpperStack S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.eval2 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      IsWittRepresentation S (transvectionElem Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.eval2 s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have hJGe : (20 : ℝ) ≤ J := hB.powerBound3
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hTGe : (20 : ℝ) ≤ t := by
    have h1 := hB.t_lower_bound.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hTNonneg : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with huDef
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJNonneg _
  have hJPow2 : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => rpow_div_twenty_eq_pow2 hJNonneg j
  have hJEq : J = u ^ 20 := by rw [← hJPow2 20]; norm_num
  have hJRpow : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hJPow2 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hJPow2 30]; norm_num
  have hJTenth : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hJPow2 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [hJEq]; ring
  have hJFive : J ^ 5 = u ^ 100 := by rw [hJEq]; ring
  have hJTen : J ^ 10 = u ^ 200 := by rw [hJEq]; ring
  have hTPowLe : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← hJEq]; exact hB.hTPowLargeLeJ
  have hTPowLeSq : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := hTPowLe
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.hTwentyLeB
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ hOneLeT (by omega)
        _ ≤ u ^ 20 := hTPowLe
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hTPowLeU : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ hOneLeT hj).trans htu
  have hUGe : (20 : ℝ) ≤ u := by
    have := hTPowLeU 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hUPowMono : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hXPowLe : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hXNonneg21 hXLe9 j
  have hKNonneg : (0 : ℝ) ≤ k := k.cast_nonneg
  have hRhoNonneg : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hHNonneg : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := hkLe8.trans ((hXPowLe 9).trans (hTPowLeU 9 (by norm_num)))
  have hHLeU : (H : ℝ) ≤ u := hH.trans ((hXPowLe 10).trans (hTPowLeU 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hXPowLe 3).trans (hTPowLeU 3 (by norm_num)))
  have hKRhoLeUSq : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (hkLe8.trans (hXPowLe 9)) (hρ.trans (hXPowLe (b + 16))) hRhoNonneg (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ hOneLeT (by omega)
      _ ≤ u ^ 2 := hTPowLeSq
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hLogNonneg)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact hTPowLeU 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hKDLeU : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans hJRpow.le) hKNonneg
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have hUpperStackLe : F.UpperStack S ≤ u ^ 30 := by
    unfold Datum3.UpperStack
    have a1 := hUPowMono 26 29 (by norm_num)
    have a2 := hUPowMono 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hUpperStackLeJ : F.UpperStack S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ hUpperStackLe
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htSpec
  have hDLeJSq : d.D (F.eval2 s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := hUPowMono 30 39 (by norm_num)
    have a2 := hUPowMono 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hKRhoLeJ : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [hJTenth]; push_cast; exact hKRhoLeUSq
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hUGe hu0
    have h2 := hUPowMono 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hPminGe : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hJTen]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨hUpperStackLeJ, hDLeJSq, hKRhoLeJ, witt_representation_mono S hR ?_ ?_⟩
  ·
    have hKPos : (0 : ℝ) < k := Nat.cast_pos.mpr hkReal
    have hOneLeK : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hkReal
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, hJEq, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := hUPowMono 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hKPos]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hOneLeK]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.ackermannBound2
    obtain ⟨-, hcb⟩ := hN.rhoRight2 k (∑ x, (a x : ℝ))
        (hku.trans (by rw [hJEq]; simpa using hUPowMono 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [hJEq]; simpa using hUPowMono 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hNNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
    have hNLamSqNonneg : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hNNonneg hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [hTGe]
    have hcBound3 : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hNNonneg
    have hμ : 2 * (mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) + S.rhoRight2 k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hLogSum5, hcb, hc1, hcBound3, hNLamSqNonneg]
    have hsq : √(2 * (mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j))
          + S.rhoRight2 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [hJFive]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, hJEq, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.UpperStack S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.UpperStack S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have hLogLe : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := hUPowMono 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', hLogLe, hHLeU]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := hUPowMono 72 99 (by norm_num)
    have a2 := hUPowMono 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hUGe]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.QuantitativeTransfer
