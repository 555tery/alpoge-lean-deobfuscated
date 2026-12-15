/- Reading edition
Combines auxiliary data, scaled values, Witt evaluation and elimination with degree,
coefficient and error estimates to derive the binary period reduction.
-/

import P.Arithmetic.B.BinaryPeriodReductionStatements
import P.Arithmetic.E.ExtendedSystemCoefficientBounds
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module

namespace BinaryFormulaReduction

theorem mul_log_term_le_constant_mul_theta (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * degreeScale2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (hQBound4 : (q : ℝ) ≤ 2 * ((degreeScale2 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ degreeScale2 k * θ := by
  set K : ℝ := ((degreeScale2 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, degreeScale2]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hSqrtLe4 : 0 ≤ s ^ 2 := sq_nonneg _
  have hInt2 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right hSqrtLe4 hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have hTheta : 0 ≤ θ := le_trans (sq_nonneg _) hInt2
  have hR5 : r ^ 2 = θ := Real.sq_sqrt hTheta
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le hInt2
  have hr0 : 0 < r := by linarith
  have hThetaMulBound : K * θ ≤ r ^ 3 := by rw [← hR5]; nlinarith
  have hqPos2 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlog : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log hqPos2 hQBound4
    have hKThetaPos : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left hInt2 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log hKThetaPos hThetaMulBound
    rw [Real.log_pow] at e2
    have e3 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have hQReal : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have hKLower11 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right hKLower11 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← hR5]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem aeval_weighted_homogeneous_scale3 {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem coeff_height_bound_natCast_mul_X {σ' : Type} (j : ℕ) (s : σ') :
    FinalAssembly2.CoeffBound ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem binary_system_coeff_height_bound {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, FinalAssembly2.CoeffBound (ρ i) (2 ^ k)) (hΛ : ∀ f, FinalAssembly2.CoeffBound (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, FinalAssembly2.CoeffBound (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    FinalAssembly2.CoeffBound (binaryExtendedSystem ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((FinalAssembly2.coeff_bound_extended_system k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((FinalAssembly2.coeff_bound_X _).sub2 (FinalAssembly2.coeff_bound_X _)).sub2
        (coeff_height_bound_natCast_mul_X j _)).mono (by nlinarith)
    · exact (((FinalAssembly2.coeff_bound_X _).sub2 ((FinalAssembly2.coeff_bound_X _).X_mul _)).sub2
        ((FinalAssembly2.coeff_bound_X _).X_mul _)).mono (by nlinarith)
  · simp only [binaryExtendedSystem]
    split_ifs with hψ
    · exact (((FinalAssembly2.coeff_bound_X _).X_mul _).sub2
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).X_mul _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem binary_system_total_degree_le {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (binaryExtendedSystem ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have hSqLe : ∀ s t : BinaryExtendedVar ι Φ Ψ, (X s * X t : MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    FinalAssembly2.totalDegree_X_mul_le s (by rw [totalDegree_X])
  have hX : ∀ s : BinaryExtendedVar ι Φ Ψ, (X s : MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have hjAux4 : ∀ s : BinaryExtendedVar ι Φ Ψ, ((j : MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (FinalAssembly2.totalDegree_extended_system_le k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((hjAux4 _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hSqLe _ _).trans (by omega)))) ((hSqLe _ _).trans (by omega)))
  · simp only [binaryExtendedSystem]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((hSqLe _ _).trans (by omega))
        ((FinalAssembly2.totalDegree_X_mul_le _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem scaled_linear_error_le2 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * degreeScale2 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ degreeScale2 k * θ := by
  have hsAux4 : Q * (4 * k + 3) ≤ 100 * degreeScale2 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : degreeScale2 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * degreeScale2 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < degreeScale2 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * degreeScale2 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsAux4.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hTheta : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ degreeScale2 k := by exact_mod_cast (show 1 ≤ degreeScale2 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ degreeScale2 k * θ := le_mul_of_one_le_left hTheta hK

end BinaryFormulaReduction

set_option maxHeartbeats 1000000 in
theorem binary_formula_reduction : BinaryFormulaReduction := by
  intro hAuxExists hBaseBounds hSections hFirstStage4 paired_coordinate_bound E n a B hE hn ha hCApplied
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ hPhiFactor hak hx hEvalEq6
  by_contra hlt
  push_neg at hlt
  have hKCube : 3 ≤ k := ha.trans hak
  have hPhiBound11 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := hAuxExists F ι κ Φ Ψ n k c hn hPhiBound11
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, hSectionBound, hLogHouseA2, hBetaEstimate2, hHLeBetaTheta, hVal2⟩ := hSections F ι κ Φ Ψ n k c H x hn hKCube hPhiBound11 hx
  set k' : ℕ := degreeScale2 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with hIndexJ
  set t : ℝ := c.θ / J with ht
  have hBasicBound : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ hBasicBound
  have hPAux2 : ((constantFromBound B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hBasicBound (by omega)) (by positivity)) hlt
  have hThetaLower4 : (((100 * degreeScale2 k * (B (degreeScale2 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have hKLower13 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have hThetaLe : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * degreeScale2 k * (B (degreeScale2 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) hThetaLower4
  have hTheta : 0 < c.θ := by linarith
  have hJNonneg : 0 < J := by positivity
  have htLower : t = 1 / k' := by rw [ht, hIndexJ]; field_simp
  have hPos12 : 0 ≤ t := by rw [htLower]; positivity
  let τ : BinaryExtendedVar ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → BinaryExtendedVar ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let natCoordinate : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set choices : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have hLocalData8 := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F
  have hELocal : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hPowSplit : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have hkPrimeEq2 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hSqLeCube2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hkCubeLeFourth : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hkRealLower : (3 : ℝ) ≤ k := by exact_mod_cast hKCube
  have hkPrimeReal : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [hkPrimeEq2]; push_cast; ring
  have hkCubeLeFourthReal : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have hThetaLe5 : c.θ ≤ J := by rw [hIndexJ]; exact le_mul_of_one_le_left hTheta.le hKLower13
  have hOneLeKFourth2 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hPowBound8 : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ hTheta.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left hkRealLower (by positivity)
  have hp0 := hPowBound8 0
  have hp1 := hPowBound8 1
  have hp2 := hPowBound8 2
  have hp3 := hPowBound8 3
  norm_num at hp0 hp1 hp2 hp3
  have hFrameEstimate : taylorJetHeightBound n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have hOneLeCard2 : Fintype.card (BinaryExtendedVar ι Φ Ψ) ≤ 7 * a := by
    simp only [BinaryExtendedVar, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [hPhiFactor]
  have hCardSum2 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [hPhiFactor]
  have hkMul : B k' ≤ constantFromBound B k := by
    unfold constantFromBound
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have hJPrime3 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 hkMul
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (constantFromBound B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := hThetaLe5
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → taylorJetHeightBound n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 hTheta.le; linarith
    · rw [htLower, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hrBounds : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → taylorJetHeightBound n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [hkPrimeReal]; linarith
  have hQuarter : (k' : ℝ) / 4 * t = 1 / 4 := by rw [htLower]; field_simp
  have hτ : ∀ l, taylorJetHeightBound n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have hFour : taylorJetHeightBound n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [hkPrimeReal]; linarith) le_rfl
      rwa [hQuarter] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact hrBounds (c.w l) h1 (by omega)
    · show taylorJetHeightBound n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hrBounds 1 le_rfl (by omega)
      · exact hFour
    · exact hFour
    · cases b
      · have hEMatrix := hELocal f
        exact hrBounds (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact hFour
    · show taylorJetHeightBound n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using hrBounds 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [hkPrimeReal]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact hFour
    · have hEMatrix := hELocal f
      exact hrBounds (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have hNonzero := H.ne
  have hChoicesNe : choices ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hNonzero.2.2.1 hNonzero.2.2.2) hNonzero.2.1) ha₁) hM₁) hβ
  have hLogNormLeHouse : ∀ y : 𝓞 F, y ≠ 0 → logNorm2 y ≤ logHouse y := fun y hy => (hLocalData8 y y hy hy).2.1
  have hUBound12 : logNorm2 H.U ≤ 14 * k ^ 3 * c.θ := (hLogNormLeHouse _ hNonzero.2.1).trans H.small.2.2.2.1
  have hLogNormA : logNorm2 a₁ ≤ 2 * c.θ := (hLogNormLeHouse _ ha₁).trans hLogHouseA2
  have hImageMem : ∀ rankIndex < 2, g rankIndex ≤ k' ∧ natCoordinate rankIndex ∣ choices ∧ logNorm2 (natCoordinate rankIndex) ≤ J / 4 ∧ 0 ≤ γ rankIndex ∧
      γ rankIndex + 1 / k' ≤ g rankIndex * (logNorm2 (natCoordinate rankIndex) / J) := by
    intro rankIndex hJ3
    have hJBound3 : J = k' * c.θ := hIndexJ
    have hLeEstimate : (1 : ℝ) / k' = c.θ / J := by rw [hJBound3]; field_simp
    interval_cases rankIndex
    · simp only [g, natCoordinate, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJBound3, hkPrimeReal]; linarith
      · have hp := H.place.2
        rw [← htLower, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ hJNonneg.le
        push_cast at hp ⊢; linarith
    · simp only [g, natCoordinate, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [hJBound3, hkPrimeReal]; linarith
      · rw [hLeEstimate, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (logNorm2 a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * logNorm2 a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ hJNonneg.le
        push_cast
        have := mul_le_mul_of_nonneg_left hSectionBound (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have hLogNormChoices : logNorm2 choices ≤ k' * J := by
    have e1 := (hLocalData8 _ _ hNonzero.2.2.1 hNonzero.2.2.2).2.2.1
    have n1 := mul_ne_zero hNonzero.2.2.1 hNonzero.2.2.2
    have e2 := (hLocalData8 _ _ n1 hNonzero.2.1).2.2.1
    have hFirstBound4 := mul_ne_zero n1 hNonzero.2.1
    have e3 := (hLocalData8 _ _ hFirstBound4 ha₁).2.2.1
    have sampleDegrees := mul_ne_zero hFirstBound4 ha₁
    have hEstimate12 := (hLocalData8 _ _ sampleDegrees hM₁).2.2.1
    have hPeriod2 := mul_ne_zero sampleDegrees hM₁
    have hRelBound := (hLocalData8 _ _ hPeriod2 hβ).2.2.1
    have b1 := (hLogNormLeHouse _ hNonzero.2.2.1).trans H.small.2.2.1
    have b2 := H.small.2.2.2.2
    have first_construction_cost_le_size := (hLogNormLeHouse _ hM₁).trans hBetaEstimate2
    have first_size_le_two_pow_T := (hLogNormLeHouse _ hβ).trans hHLeBetaTheta
    rw [hMb, hRelBound, hEstimate12, e3, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [hIndexJ, hkPrimeReal]
    rw [this]
    have hsum : logNorm2 H.M + logNorm2 Θ + logNorm2 H.U + logNorm2 a₁ + logNorm2 M₁ + logNorm2 β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have hAtZero : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left hAtZero (by linarith)
  have hRelation := hCApplied F (BinaryExtendedVar ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J hOneLeCard2 hCardSum2 (by omega)
    (by omega) hJPrime3
  obtain ⟨q, hq, hQBound4, hq'⟩ := hRelation pl natCoordinate g τ γ choices (by linarith) hτ hImageMem hChoicesNe hLogNormChoices
  obtain ⟨hlq, hLogQBound9⟩ := FinalAssembly2.log_prime_bounds k (B (degreeScale2 k)) c.θ hKCube hThetaLower4 q hq.two_le hQBound4
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hiBound2 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hTheta.le hLogQPos.le)
    rw [← hi] at this
    exact (le_div_iff₀ hLogQPos).1 this
  have hThetaLeSuccLog : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ hLogQPos).1 this.le)
  have hiBound3 : 0 < i := Nat.floor_pos.2 ((one_le_div hLogQPos).2 hlq)
  obtain ⟨Y, e, hYInitial, hDiffHas, ⟨hYComparison, hSmallBound3⟩, hBoxLeft, ⟨hYAux3, heProp⟩, ⟨hBoxRight, hBoxRightAux⟩, hBetaFactor, hYBound22, hYSpec20⟩ :=
    hVal2 q i hq.two_le hiBound2 hThetaLeSuccLog hiBound3
  have hPoint4 : ∀ l, HasConstantTaylorJet n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (logHouse (Y l) - e l * Real.log q) ≤ J := by
    have hSumLe := BinaryFormulaReduction.mul_log_term_le_constant_mul_theta k (B k') c.θ (1 + Real.log (finrank ℚ F)) hKCube hBasicBound hPAux2 q hq.two_le hQBound4
    have hQuarterPowLe : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (hYBound22 l).2.1
      have hkFourthThetaNonneg : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [hIndexJ, hkPrimeReal]; linarith
    have hArith : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hiBound2 (by positivity)
    intro l
    obtain ⟨hf, heAux, hlh⟩ := hYBound22 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact hArith (c.w l) _ (hYInitial l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using hArith 1 _ (by rw [hSmallBound3, one_mul])
        · exact hQuarterPowLe _
      · exact hQuarterPowLe _
      · cases b
        · exact hArith _ _ (hBoxLeft f ψ)
        · exact hQuarterPowLe _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using hArith 1 _ (by rw [heProp, one_mul])
        · subst h3
          rw [hBoxRightAux]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact hQuarterPowLe _
      · exact hArith _ _ (hBetaFactor f).2
    · calc ((B k' : ℕ) : ℝ) * (logHouse (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := hSumLe
  have hPolyBound : ∀ r, SmallHeight k' (B k') J (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have hCoe : ∀ i, FinalAssembly2.CoeffBound (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have hLambdaCont : ∀ f, FinalAssembly2.CoeffBound (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have hMuEq4 : ∀ f, ∀ ψ ∈ c.use f, FinalAssembly2.CoeffBound (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(BinaryFormulaReduction.binary_system_total_degree_le k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := BinaryFormulaReduction.binary_system_coeff_height_bound k j _ _ _ _ x hCoe hLambdaCont hMuEq4 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hLogHeight2 := FinalAssembly2.integer_log_height_le_log (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left hLogHeight2 (Nat.cast_nonneg _)) ?_
    apply BinaryFormulaReduction.scaled_linear_error_le2 k (B k') c.θ (1 + Real.log (finrank ℚ F)) hKCube hBasicBound hPAux2
    have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (FinalAssembly2.log_coeff_size_le_four_mul k hKCube)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast hPhiBound11
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have hAuxBound : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hAuxBound
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have hLowerBound := Real.log_nonneg hOneLeFinrank
      push_cast at hAuxBound
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, hSigmaLeM, hkp, hVanish2⟩ := hq' Y e (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j) hPoint4
    (fun r => ⟨hPolyBound r, hYSpec20 r⟩) (fun rankIndex hJ3 => by interval_cases rankIndex <;> simp [pl, natCoordinate, hDiffHas, hYAux3])
  obtain ⟨linForm2, hq5⟩ : ∃ linForm2 : ResidueClosureWittVectors p, (q : ResidueClosureWittVectors p) * linForm2 = 1 := by
    have hNonzero : ((q : ℕ) : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : ResidueClosureWittVectors p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) q
      rw [show (q : ResidueClosureWittVectors p).coeff 0 = WittVector.constantCoeff (q : ResidueClosureWittVectors p) from rfl, this]
      exact hNonzero)
    exact hu.exists_right_inv
  let z' : BinaryExtendedVar ι Φ Ψ → ResidueClosureWittVectors p := fun l => linForm2 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : ResidueClosureWittVectors p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, hq5, one_pow, one_mul]
  have hK := hVanish2 z' hz'
  obtain ⟨h, δ, hhNonneg2, hhom, hδ, hmem⟩ := hEvalEq6 p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : degreeScale2 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : degreeScale2 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨hOneLeOmega, hOmegaBound6⟩ := hFirstStage4 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' hPos12
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := hELocal f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) hPos12)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := hELocal f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) hPos12)
    hmem
  let n_le_T : Fin 6 → BinaryExtendedVar ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := paired_coordinate_bound p n k (2 * k + 2) k' (60 * k ^ 4) j δ (BinaryExtendedVar ι Φ Ψ) _ n_le_T (.inr (.inl false)) (.inr (.inl true))
    (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn hhNonneg2 hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : degreeScale2 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, n_le_T]) (by simp [g]) hOneLeOmega (by
      apply le_of_eq
      simp [τ, γ, n_le_T]
      ring) hOmegaBound6
  have h0 := hK _ h2
  rw [(hBaseBounds p n k' (BinaryExtendedVar ι Φ Ψ) _ (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (n_le_T 2) ^ k * X (n_le_T 5) ^ (60 * k ^ 4 + k))) := by
    have hFactorUnit : IsUnit linForm2 := ⟨⟨linForm2, q, by rw [mul_comm]; exact hq5, hq5⟩, rfl⟩
    have hMapMul := hSigmaLeM
    simp only [hMb, map_mul] at hMapMul
    have uβ := isUnit_of_mul_isUnit_right hMapMul
    have r1 := isUnit_of_mul_isUnit_left hMapMul
    have hRightUnit2 := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have ua := isUnit_of_mul_isUnit_right r2
    have hImageEq2 := isUnit_of_mul_isUnit_left r2
    have evalFour := isUnit_of_mul_isUnit_left hImageEq2
    have hProdNonneg3 := isUnit_of_mul_isUnit_left evalFour
    have hEvalRightUnit := isUnit_of_mul_isUnit_right evalFour
    have hPointwise : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        linForm2 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (linForm2 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (hYInitial l).1, (hYInitial l).2, ← pow_mul, mul_comm i]
      rw [hcomp, BinaryFormulaReduction.aeval_weighted_homogeneous_scale3 σ (c.lead f).1.2.2.1]
      simp only [z', (hBetaFactor f).1, (hBetaFactor f).2, map_mul]
      have hEMatrix := hELocal f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul linForm2 i]
      ring
    have hOmegaPos : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (linForm2 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, hPointwise]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, hOmegaPos]
    refine ((IsUnit.mul ?_ (hFactorUnit.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (hFactorUnit.pow _).mul (by rw [hYComparison]; exact hProdNonneg3)
    · rw [map_mul]; exact uβ.mul hEvalRightUnit
    · exact ((hFactorUnit.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [hYAux3]; exact ua)).pow _
    · exact ((hFactorUnit.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [hBoxRight]; exact hRightUnit2)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p))).ne_zero
  exact pow_ne_zero _ hc h0

end ArithmeticCore.Flat
