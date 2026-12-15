/- Reading edition
Introduces the trivial free system with empty parameters and proves level and exponent
inequalities, then combines them by contradiction to establish the overall tower height
bound.
-/

import P.Arithmetic.T.TangentSystemHeightIteration
import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure
import P.NumberFields.N.NumberFieldHeightRecursionProperties

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open StatementData (ht logarithmicRadical2)

theorem lt_level_step (d n L : ℕ) : L < factorialTowerBound d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_iterated_level_update (d n : ℕ) : ∀ s L, L ≤ (fun L => factorialTowerBound d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lt_level_step d n L; omega : L ≤ factorialTowerBound d n L + d + 3).trans (le_iterated_level_update d n s _)

theorem double_exp_add_two_pow_le (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem bounded_mono135 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem system_size_mono2 {σ : Type} {r g g' : ℕ} {𝓛 : RationalPolynomialData σ r} (hg : g ≤ g') (h : 𝓛.Size2 g) : 𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono135 hg (h.2.1 i), fun i => bounded_mono135 hg (h.2.2 i)⟩

def freeSystem (d : ℕ) : RationalPolynomialData (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem free_system_size (d g : ℕ) : (freeSystem d).Size2 g :=
  ⟨by
    have : IsEmpty (freeSystem d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [freeSystem], by simp [freeSystem]⟩, fun i => i.elim0⟩

theorem free_system_regular {k : Type} [Field k] (d : ℕ) (c : (freeSystem d).γ → k) (a : Fin d → k) :
    isRegularAtPoint (freeSystem d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ hEq _ => funext fun l => hEq l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem free_system_height_eq_one {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (freeSystem d).γ → k) : height2 c = 1 := by
  have : IsEmpty (freeSystem d).γ := (inferInstance : IsEmpty Empty)
  simp [height2]

theorem ht_nonneg3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem twice_le_scaled_power (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem height_budget_after_extension {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (hIndexJ : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have hTNonneg : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have hDenomPos : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hDenomPos]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) hTNonneg
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem tower_height_bound3 : TowerHeightBound := by
  intro hL hN hK hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have hOneLeScale : ∀ B : ℕ, 1 ≤ logDegreeDiscScale B k := fun B => ((hL k).2 B).1
  have hScaleMono : ∀ B B' : ℕ, B ≤ B' → logDegreeDiscScale B k ≤ logDegreeDiscScale B' k := fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := ht_nonneg3 x₀
  have hSumNonneg : 0 ≤ logarithmicRadical2 x₀ + logRootDiscriminant F := add_nonneg (logarithmic_radical_nonneg x₀) (log_root_discriminant_nonneg F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + logRootDiscriminant F) := mul_nonneg (by positivity) hSumNonneg
  have S0 : 0 ≤ (descentHeightConstant d n : ℝ) * logDegreeDiscScale (descentLevelConstant d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hOneLeScale (descentLevelConstant d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical2 x₀ + logRootDiscriminant F) +
      descentHeightConstant d n * logDegreeDiscScale (descentLevelConstant d n) k < ht x₀ := by
    simp only [logDegreeDiscScale, logRootDiscriminant]; linarith
  have hX : ht x₀ / (n + 2) ≤ symmetricTowerExcess x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical2 x₀ + logRootDiscriminant F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [symmetricTowerExcess, div_le_iff₀ (by positivity)]
    linarith
  have hMainInduct : ∀ (s L : ℕ) (𝓛 : RationalPolynomialData (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.Size2 (2 ^ 2 ^ L) → isRegularAtPoint 𝓛 c (lmulCharpolyCoeffs k d x₀) →
      2 ^ 2 ^ (fun L => factorialTowerBound d n L + d + 3)^[s] L ≤ descentLevelConstant d n →
      (descend_point_through_preimmersion d n s L : ℝ) * (height2 c + logDegreeDiscScale (descentLevelConstant d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ hAtomCount2 hst _ hIndexJ
      have z := hK d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpolyCoeffs k d x₀) le_rfl hAtomCount2 hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ height2 c := by
        unfold height2; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg3 (c i); linarith
      have : (importedProjectiveLevelBound d 3 (2 ^ 2 ^ L) : ℝ) * height2 c ≤
          (descend_point_through_preimmersion d n 0 L : ℝ) * (height2 c + logDegreeDiscScale (descentLevelConstant d n) k) := by
        rw [descend_point_through_preimmersion]; exact mul_le_mul_of_nonneg_left (by linarith [hOneLeScale (descentLevelConstant d n)]) (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL hAtomCount2 hst hE hIndexJ
      have hl := lt_level_step d n L
      have hIterSucc : (fun L => factorialTowerBound d n L + d + 3)^[s + 1] L =
          (fun L => factorialTowerBound d n L + d + 3)^[s] (factorialTowerBound d n L + d + 3) := Function.iterate_succ_apply _ s L
      have hTowerLe : 2 ^ 2 ^ factorialTowerBound d n L ≤ descentLevelConstant d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := le_iterated_level_update d n s (factorialTowerBound d n L + d + 3)
        rw [hIterSucc]; omega
      have hc0 : 0 ≤ height2 c := by
        unfold height2; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg3 (c i); linarith
      have hErrNonneg : 0 ≤ height2 c + logDegreeDiscScale (descentLevelConstant d n) k := by linarith [hOneLeScale (descentLevelConstant d n)]
      rw [descend_point_through_preimmersion] at hIndexJ
      have hBoundEq : (((2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) + 2) ^
          2 ^ 2 ^ factorialTowerBound d n L : ℕ) : ℝ) * (height2 c + logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k) ≤ ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [hScaleMono _ _ hTowerLe]) (Nat.cast_nonneg _)) hIndexJ
      have rel := hS k F d n L (2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 hAtomCount2 hst (by omega) hL hX hBoundEq
      have hTowerMono : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ factorialTowerBound d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨newSize, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ factorialTowerBound d n L) 𝓛 c (lmulCharpolyCoeffs k d x₀) _
        (system_size_mono2 hTowerMono hAtomCount2) hst rel
      have hBound := twice_le_scaled_power (descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3)) (2 ^ 2 ^ factorialTowerBound d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) : ℝ) * (height2 c + logDegreeDiscScale (descentLevelConstant d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hErrNonneg) hIndexJ
        exact_mod_cast hBound
      refine ih (factorialTowerBound d n L + d + 3) newSize c' (by omega) (by omega)
        (system_size_mono2 (double_exp_add_two_pow_le _ _) sz') st' (hIterSucc ▸ hE) (height_budget_after_extension H0 hh' hJ2)
  refine hMainInduct d (d + n + 2) (freeSystem d) (fun i => Empty.elim i) rfl le_rfl (free_system_size _ _) (free_system_regular _ _ _)
    le_rfl ?_
  rw [free_system_height_eq_one]
  have hF : (descentHeightConstant d n : ℝ) = 2 * descend_point_through_preimmersion d n d (d + n + 2) := by rw [descentHeightConstant]; push_cast; ring
  have hDescendNonneg : (0 : ℝ) ≤ descend_point_through_preimmersion d n d (d + n + 2) := Nat.cast_nonneg _
  have := hOneLeScale (descentLevelConstant d n)
  calc (descend_point_through_preimmersion d n d (d + n + 2) : ℝ) * (1 + logDegreeDiscScale (descentLevelConstant d n) k)
      ≤ descend_point_through_preimmersion d n d (d + n + 2) * (2 * logDegreeDiscScale (descentLevelConstant d n) k) := mul_le_mul_of_nonneg_left (by linarith) hDescendNonneg
    _ = descentHeightConstant d n * logDegreeDiscScale (descentLevelConstant d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end ArithmeticCore.UniformExplicitBoundsForm
