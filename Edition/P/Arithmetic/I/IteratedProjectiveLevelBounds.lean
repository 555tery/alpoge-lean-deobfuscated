/- Reading edition
Constructs an unconstrained initial system and bounds the iterated level recurrence by
factorial growth to obtain an explicit triple-exponential projective estimate.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent
import P.NumberFields.N.NumberFieldHeightRecursion

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.One ArithmeticCore.NumberFields
  ArithmeticCore.NumberFields.Constants2
open StatementData (ht logarithmicRadical2)

theorem lt_level_step (d n L : ℕ) : L < factorialTowerBound d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_iterated_level_update (d n : ℕ) : ∀ s L, L ≤ (fun L => factorialTowerBound d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lt_level_step d n L; omega : L ≤ factorialTowerBound d n L + d + 3).trans
        (le_iterated_level_update d n s _)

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

theorem bounded_mono135 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem system_size_mono2 {σ : Type} {r g g' : ℕ} {𝓛 : RationalPolynomialData σ r} (hg : g ≤ g') (h : 𝓛.Size2 g) :
    𝓛.Size2 g' :=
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

theorem free_system_height_eq_one {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (freeSystem d).γ → k) :
    parameterHeight c = 1 := by
  have : IsEmpty (freeSystem d).γ := (inferInstance : IsEmpty Empty)
  simp [parameterHeight]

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

theorem height_bound_of_system_descent : TowerHeightBound := by
  intro hL hN hK hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have hOneLeScale : ∀ B : ℕ, 1 ≤ logDegreeDiscScale B k := fun B => ((hL k).2 B).1
  have lie_lattice_bound_mono : ∀ B B' : ℕ, B ≤ B' → logDegreeDiscScale B k ≤ logDegreeDiscScale B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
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
      (descend_point_through_preimmersion d n s L : ℝ) * (parameterHeight c + logDegreeDiscScale (descentLevelConstant d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ hAtomCount2 hst _ hIndexJ
      have z := hK d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpolyCoeffs k d x₀) le_rfl hAtomCount2 hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ parameterHeight c := by
        unfold parameterHeight; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            ht_nonneg3 (c i); linarith
      have : (importedProjectiveLevelBound d 3 (2 ^ 2 ^ L) : ℝ) * parameterHeight c ≤
          (descend_point_through_preimmersion d n 0 L : ℝ) * (parameterHeight c + logDegreeDiscScale (descentLevelConstant d n) k) := by
        rw [descend_point_through_preimmersion]; exact mul_le_mul_of_nonneg_left (by linarith [hOneLeScale (descentLevelConstant d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL hAtomCount2 hst hE hIndexJ
      have hl := lt_level_step d n L
      have CanMatch : (fun L => factorialTowerBound d n L + d + 3)^[s + 1] L =
          (fun L => factorialTowerBound d n L + d + 3)^[s] (factorialTowerBound d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have hTowerLe : 2 ^ 2 ^ factorialTowerBound d n L ≤ descentLevelConstant d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := le_iterated_level_update d n s (factorialTowerBound d n L + d + 3)
        rw [CanMatch]; omega
      have hc0 : 0 ≤ parameterHeight c := by
        unfold parameterHeight; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            ht_nonneg3 (c i); linarith
      have hEstimate14 : 0 ≤ parameterHeight c + logDegreeDiscScale (descentLevelConstant d n) k := by linarith [hOneLeScale (descentLevelConstant d n)]
      rw [descend_point_through_preimmersion] at hIndexJ
      have hBoundEq : (((2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) + 2) ^
          2 ^ 2 ^ factorialTowerBound d n L : ℕ) : ℝ) * (parameterHeight c + logDegreeDiscScale (2 ^ 2 ^ factorialTowerBound d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [lie_lattice_bound_mono _ _ hTowerLe]) (Nat.cast_nonneg _)) hIndexJ
      have rel := hS k F d n L (2 * (2 ^ 2 ^ factorialTowerBound d n L + 1) ^ d * descend_point_through_preimmersion d n s
          (factorialTowerBound d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 hAtomCount2 hst (by omega) hL hX hBoundEq
      have hTowerMono : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ factorialTowerBound d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨newSize, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ factorialTowerBound d n L) 𝓛 c (lmulCharpolyCoeffs k d x₀) _
        (system_size_mono2 hTowerMono hAtomCount2) hst rel
      have hMulLe17 := twice_le_scaled_power (descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3))
          (2 ^ 2 ^ factorialTowerBound d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) : ℝ) *
          (parameterHeight c + logDegreeDiscScale (descentLevelConstant d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hEstimate14) hIndexJ
        exact_mod_cast hMulLe17
      refine ih (factorialTowerBound d n L + d + 3) newSize c' (by omega) (by omega)
        (system_size_mono2 (double_exp_add_two_pow_le _ _) sz') st' (CanMatch ▸ hE) (height_budget_after_extension H0 hh' hJ2)
  refine hMainInduct d (d + n + 2) (freeSystem d) (fun i => Empty.elim i) rfl le_rfl (free_system_size _ _)
      (free_system_regular _ _ _)
    le_rfl ?_
  rw [free_system_height_eq_one]
  have hF : (descentHeightConstant d n : ℝ) = 2 * descend_point_through_preimmersion d n d (d + n + 2) := by
    rw [descentHeightConstant]; push_cast; ring
  have hDescendNonneg : (0 : ℝ) ≤ descend_point_through_preimmersion d n d (d + n + 2) := Nat.cast_nonneg _
  have := hOneLeScale (descentLevelConstant d n)
  calc (descend_point_through_preimmersion d n d (d + n + 2) : ℝ) * (1 + logDegreeDiscScale (descentLevelConstant d n) k)
      ≤ descend_point_through_preimmersion d n d (d + n + 2) * (2 * logDegreeDiscScale (descentLevelConstant d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) hDescendNonneg
    _ = descentHeightConstant d n * logDegreeDiscScale (descentLevelConstant d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end ArithmeticCore.UniformExplicitBoundsForm

end

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One ArithmeticCore.V.FourPointHypotheses
open StatementData (expTower)

theorem level_update_le_factorial_mul {d n L : ℕ} (hL : d + 2 ≤ L) :
    factorialTowerBound d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have hWeight4 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [factorialTowerBound, towerExponent, factorialBound]
  generalize (d + 3).factorial = f at hWeight4 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) hWeight4]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left hWeight4 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem level_step_strictly_increases (d n L : ℕ) : L < factorialTowerBound d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_level_update_iterate (d n s : ℕ) : ∀ L, L ≤ (fun L => factorialTowerBound d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := level_step_strictly_increases d n L; omega) (ih _)

theorem level_iterate_le_factorial_power_mul (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => factorialTowerBound d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (level_update_le_factorial_mul hL))

theorem projective_level_three_bound (additionLawsExistIff : GrowthIterationProperties) {d L : ℕ} (hL : d + 2 ≤ L) :
    importedProjectiveLevelBound d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : importedProjectiveLevelBound d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (additionLawsExistIff d).2.1 (9 ^ 3) _
  have hLSuccLe : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have hBigBound : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos hBigBound

theorem recursive_level_triple_exp_bound (additionLawsExistIff : GrowthIterationProperties) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    descend_point_through_preimmersion d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => factorialTowerBound d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [descend_point_through_preimmersion, Function.iterate_zero_apply, add_zero]
    exact projective_level_three_bound additionLawsExistIff hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (factorialTowerBound d n L + d + 3) (by omega)
    have h₂ := le_level_update_iterate d n s (factorialTowerBound d n L + d + 3)
    rw [descend_point_through_preimmersion, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => factorialTowerBound d n L + d + 3)^[s] (factorialTowerBound d n L + d + 3) = X at h₁ h₂ ⊢
    generalize descend_point_through_preimmersion d n s (factorialTowerBound d n L + d + 3) = F at h₁
    generalize factorialTowerBound d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have hELtPow : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP hELtPow ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hGBound : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have hDoubleExpBound : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left hDoubleExpBound _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem explicit_projective_level_bound : descentConstantsTowerBound := fun additionLawsExistIff d n => by
  have hF := recursive_level_triple_exp_bound additionLawsExistIff d n d (d + n + 2) (by omega)
  have hI := level_iterate_le_factorial_power_mul d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have hWeight4 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at hWeight4 fd
    have hgPos : 0 < g := by omega
    have hEstimate14 : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos hgPos _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g hWeight4
    have hNLe : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos hgPos hgPos)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) hEstimate14
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hgPos (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * descend_point_through_preimmersion d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => factorialTowerBound d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => factorialTowerBound d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end ArithmeticCore.UniformExplicitBoundsForm
