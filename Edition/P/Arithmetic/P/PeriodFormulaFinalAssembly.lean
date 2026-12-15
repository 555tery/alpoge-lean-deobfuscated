/- Reading edition
Combines auxiliary data existence, scaled value realization, an additional identity and
Witt evaluation compatibility to establish the final period formula reduction.
-/

import P.Arithmetic.E.ExtendedSystemCoefficientBounds
import P.Arithmetic.W.WeightedScalingAndWittUnits
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.NumberFields.F.FrobeniusPowerEvaluationAtWittUnitsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

set_option maxHeartbeats 1600000 in
theorem final_assembly2 : FinalAssembly2 := by
  intro hAuxExists hFiber hLiftAux22 hBaseBounds E n a B hn ha hCApplied
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c M0 hι hκ hΦ hΨ hak hMBound hThetaBound16 hθ
  have hKCube : 3 ≤ k := ha.trans hak
  have hPhiBound11 : Fintype.card Φ ≤ k := hΦ.trans hak
  obtain ⟨H⟩ := hAuxExists F ι κ Φ Ψ n k c hn hPhiBound11
  have hLocalData8 := ArithmeticCore.NumberFields.CoordDual.Data2.log_norm_properties F
  obtain ⟨hDiscNeZero, hU3, hMNe2, hThetaPos⟩ := H.ne
  obtain ⟨-, hFortyLe, hHeightM, hUHeight, hSmallSpec⟩ := H.small
  obtain ⟨-, hUBound12⟩ := H.place
  have hTheta : 0 ≤ c.θ := by linarith
  have hkBound5 : (3 : ℝ) ≤ k := by exact_mod_cast hKCube
  have hKLe : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hkBound6 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowSplit : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkLeSq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have hSqLeCube3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hCubeLeFourth2 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  set k' : ℕ := degreeScale2 k with hk'
  have hkPrimeCast : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by simp [hk', degreeScale2]
  have hkPrimeLarge : (81000 : ℝ) ≤ k' := by rw [hkPrimeCast]; nlinarith
  have hkPos2 : (0 : ℝ) < k' := by linarith
  set J : ℝ := (k' : ℝ) * c.θ with hIndexJ
  have hJPos : 0 < J := mul_pos hkPos2 (by linarith)
  set t : ℝ := c.θ / J with ht
  have htJ : t * J = c.θ := div_mul_cancel₀ _ hJPos.ne'
  have ht' : t = 1 / k' := by rw [ht, hIndexJ]; field_simp
  have hPos12 : 0 ≤ t := by rw [ht']; positivity
  have hOneLeFinrank : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hX1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ (by linarith [Real.log_nonneg hOneLeFinrank])
  have hEvalZero27 : ((constantFromBound B k : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX1) hθ
  have hBTau : B k' ≤ constantFromBound B k := by
    have h1 : B k' + 1 ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by exact_mod_cast hkPos2))
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow (by norm_num) _))
  have hBTheta : (B k' : ℝ) ≤ c.θ := le_trans (by exact_mod_cast hBTau) hEvalZero27
  have hLogBoundLeJ : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J :=
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (constantFromBound B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hBTau) (le_trans zero_le_one hX1)
      _ ≤ c.θ := hθ
      _ ≤ J := by rw [hIndexJ]; nlinarith
  have hcBound : Fintype.card (Ext ι Φ Ψ) ≤ 5 * a ^ 2 := by
    simp only [Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have hCastC : Fintype.card (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hΦ hΨ]
  have h5 : 5 * a ^ 2 ≤ k' := by
    have : a ^ 2 ≤ k ^ 4 := (Nat.pow_le_pow_left hak 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    simp only [hk', degreeScale2]; linarith
  have h1s : 1 ≤ 5 * a ^ 2 := by nlinarith
  let N : Φ → Ψ → ℕ := fun f ψ => 10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)
  have hParameterBounds3 : ∀ f ψ, 1 ≤ N f ψ ∧ 4 * N f ψ ≤ k' ∧ c.E + c.lam f ≤ 10 * k ^ 3 := by
    intro f ψ
    have hE := c.size.2.1
    have hl := (c.lead f).1.2.2.2
    have hm := min_le_right (c.mu f ψ) (k ^ 2)
    simp only [N, hk', degreeScale2]
    generalize min (c.mu f ψ) (k ^ 2) = m at *
    generalize k ^ 2 = K2 at *
    generalize k ^ 3 = ProductExpansionNormBounds at *
    generalize k ^ 4 = CliffordSums at *
    omega
  let τ : Ext ι Φ Ψ → ℝ := Sum.elim (fun l => c.w l * t) (Sum.elim (fun j : Fin 4 => if j = 1 then t else 1 / 4)
    (Sum.elim (fun _ => 1 / 4) (fun x : Φ × Ψ × Bool => bif x.2.2 then 1 / 4 else (N x.1 x.2.1 : ℝ) * t)))
  let γ : ℕ → ℝ := fun _ => (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set M' : 𝓞 F := M0 * H.M * Θ * H.U with hM'
  have hFrameEstimate : taylorJetHeightBound n F ≤ c.θ := c.size.1
  have hFourLeJ : 4 * taylorJetHeightBound n F ≤ J := by rw [hIndexJ]; nlinarith
  have hq4 : taylorJetHeightBound n F ≤ 1 / 4 * J := by linarith
  have hTransc3 : t * k' = 1 := by rw [ht']; field_simp
  have hStrictAtK : ∀ x : ℝ, 4 * x ≤ k' → x * t ≤ 1 / 4 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_right hx hPos12]
  have hFourLe4 : t ≤ 1 / 4 := by simpa using hStrictAtK 1 (by linarith)
  have hτ : ∀ l, taylorJetHeightBound n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    rintro (l | j | x | ⟨f, ψ, _ | _⟩)
    · have hw := c.size.2.2 l
      have hw1 : (1 : ℝ) ≤ c.w l := by exact_mod_cast hw.1
      have hwk : (c.w l : ℝ) ≤ k := by exact_mod_cast hw.2.1
      show taylorJetHeightBound n F ≤ c.w l * t * J ∧ (c.w l : ℝ) * t ≤ 1 / 4
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, hStrictAtK _ (by rw [hkPrimeCast]; nlinarith)⟩
    · show taylorJetHeightBound n F ≤ (if j = 1 then t else 1 / 4) * J ∧ (if j = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · exact ⟨by rw [htJ]; exact hFrameEstimate, hFourLe4⟩
      · exact ⟨hq4, le_rfl⟩
    · exact ⟨hq4, le_rfl⟩
    · obtain ⟨h1, h2, -⟩ := hParameterBounds3 f ψ
      show taylorJetHeightBound n F ≤ (N f ψ : ℝ) * t * J ∧ (N f ψ : ℝ) * t ≤ 1 / 4
      have hFirst : (1 : ℝ) ≤ N f ψ := by exact_mod_cast h1
      have h2' : 4 * (N f ψ : ℝ) ≤ k' := by exact_mod_cast h2
      refine ⟨by rw [mul_assoc, htJ]; nlinarith, hStrictAtK _ h2'⟩
    · exact ⟨hq4, le_rfl⟩
  have hLogNormU : logNorm2 H.U ≤ logHouse H.U := (hLocalData8 H.U H.U hU3 hU3).2.1
  have hImageMem : ∀ j < 1, (1 : ℕ) ≤ k' ∧ H.U ∣ M' ∧ logNorm2 H.U ≤ J / 4 ∧ 0 ≤ γ j ∧
      γ j + 1 / (k' : ℝ) ≤ ((1 : ℕ) : ℝ) * (logNorm2 H.U / J) := by
    intro j _
    refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hkPos2), dvd_mul_left _ _, ?_, by positivity, ?_⟩
    · rw [hIndexJ, hkPrimeCast]; nlinarith [mul_le_mul_of_nonneg_right hPowSplit hTheta]
    · have : (10 * (k : ℝ) ^ 3 + 3) * t ≤ logNorm2 H.U / J := by
        rw [le_div_iff₀ hJPos, mul_assoc, htJ]; exact hUBound12
      simp only [γ, Nat.cast_one, one_mul, ← ht']; push_cast; linarith
  have hMNonzero : M' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hMBound hMNe2) hThetaPos) hU3
  have hLogNormMPrime : logNorm2 M' ≤ (k' : ℝ) * J := by
    rw [hM', (hLocalData8 _ _ (mul_ne_zero (mul_ne_zero hMBound hMNe2) hThetaPos) hU3).2.2.1,
      (hLocalData8 _ _ (mul_ne_zero hMBound hMNe2) hThetaPos).2.2.1, (hLocalData8 _ _ hMBound hMNe2).2.2.1]
    have hSizeBound := (hLocalData8 H.M H.M hMNe2 hMNe2).2.1
    rw [hIndexJ, hkPrimeCast]
    nlinarith [mul_le_mul_of_nonneg_right hPowSplit hTheta, mul_le_mul_of_nonneg_right hkBound6 hTheta,
      mul_le_mul_of_nonneg_right hKLe hTheta]
  have hRelation := hCApplied F (Ext ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) 1 k' J hcBound hCastC h1s h5 hLogBoundLeJ
  obtain ⟨q, hq, hQBound4, hq'⟩ := hRelation (fun _ => .inr (.inl 0)) (fun _ => H.U) (fun _ => 1) τ γ M' hFourLeJ hτ hImageMem hMNonzero hLogNormMPrime
  have hlq := FinalAssembly2.log_prime_bounds k (B k') c.θ hKCube hEvalZero27 q hq.two_le hQBound4
  have hLogQPos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have hi1 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg hTheta hLogQPos.le); rwa [le_div_iff₀ hLogQPos] at this
  have hDivUpper : c.θ ≤ ((i : ℝ) + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q); rw [div_lt_iff₀ hLogQPos] at this; exact this.le
  have hiBound3 : 0 < i := Nat.floor_pos.mpr (by rw [le_div_iff₀ hLogQPos, one_mul]; exact hlq.1)
  obtain ⟨Y, e, hYInitial, hDiffHas, hYComparison, hSmallBound3, hYSpec19, hYBound22, hYSpec20⟩ :=
    hFiber F ι κ Φ Ψ n k c H q i hKCube hPhiBound11 hq.two_le hi1 hDivUpper hiBound3
  have hJEstimate : 200 * (k : ℝ) ^ 4 * c.θ ≤ 1 / 4 * J := by rw [hIndexJ, hkPrimeCast]; nlinarith
  have hsize : ∀ l, HasConstantTaylorJet n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      (B k' : ℝ) * (logHouse (Y l) - e l * Real.log q) ≤ J := by
    intro l
    obtain ⟨hfl, hTermBound6, hSumLe⟩ := hYBound22 l
    refine ⟨hfl, ?_, (mul_le_mul_of_nonneg_left hSumLe (Nat.cast_nonneg _)).trans hlq.2⟩
    rcases l with l | j | x | ⟨f, ψ, _ | _⟩
    · rw [(hYInitial l).2]
      show ((c.w l * i : ℕ) : ℝ) * Real.log q ≤ c.w l * t * J
      rw [mul_assoc (c.w l : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · show _ ≤ (if j = 1 then t else 1 / 4) * J
      split_ifs with hj
      · subst hj; rw [hSmallBound3, htJ]; exact hi1
      · exact hTermBound6.trans hJEstimate
    · exact hTermBound6.trans hJEstimate
    · rw [(hYSpec19 f ψ).1]
      show ((N f ψ * i : ℕ) : ℝ) * Real.log q ≤ (N f ψ : ℝ) * t * J
      rw [mul_assoc (N f ψ : ℝ), htJ, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi1 (Nat.cast_nonneg _)
    · exact hTermBound6.trans hJEstimate
  have hCMul : ∀ j, FinalAssembly2.CoeffBound (extendedSystem2 c.ρ c.Λ c.μ c.use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) :=
    FinalAssembly2.coeff_bound_extended_system k _ _ _ _
      (fun i' m => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact_mod_cast hD.2.1 m)
      (fun f m => by exact_mod_cast (c.lead f).1.2.1 m)
      (fun f ψ hψ m => by exact_mod_cast (c.term f ψ hψ).1.2.1 m)
  have hScoreBound : ∀ j, (extendedSystem2 c.ρ c.Λ c.μ c.use j).totalDegree ≤ k + 3 :=
    FinalAssembly2.totalDegree_extended_system_le k _ _ _ _
      (fun i' => by obtain ⟨⟨D, hD⟩, -⟩ := c.rel i'; exact hD.1)
      (fun f => (c.lead f).1.1) (fun f ψ hψ => (c.term f ψ hψ).1.1)
  have hkBound9 : k + 3 ≤ k' := by simp only [hk', degreeScale2]; nlinarith
  have hFourKAux : (4 : ℝ) * k ≤ 1000 * (k : ℝ) ^ 4 := by nlinarith
  have hPolyBound : ∀ j, SmallHeight k' (B k') J (extendedSystem2 c.ρ c.Λ c.μ c.use j) := fun j => by
    refine ⟨(hScoreBound j).trans hkBound9, fun m => ?_⟩
    have hb : |(extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m| ≤ (((2 * k + 3) * 2 ^ k : ℕ) : ℤ) :=
      (hCMul j m).trans (by exact_mod_cast Nat.mul_le_mul_right _ (by omega))
    have hLogHeight2 := (FinalAssembly2.integer_log_height_le_log (Nat.succ_le_of_lt (by positivity)) hb).trans
      (FinalAssembly2.log_coeff_size_le_four_mul k hKCube)
    have hLogNonneg10 : 0 ≤ ArithmeticCore.integerLogHeight ((extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m) := by
      unfold ArithmeticCore.integerLogHeight; exact Real.log_nonneg (le_max_left _ _)
    calc (B k' : ℝ) * ArithmeticCore.integerLogHeight ((extendedSystem2 c.ρ c.Λ c.μ c.use j).coeff m) ≤ c.θ * (4 * k) :=
          mul_le_mul hBTheta hLogHeight2 hLogNonneg10 hTheta
      _ ≤ J := by rw [hIndexJ, hkPrimeCast]; nlinarith [mul_le_mul_of_nonneg_left hFourKAux hTheta]
  obtain ⟨p, hp, σ, hpq, hSigmaLeM, hkp, hVanish2⟩ := hq' Y e (extendedSystem2 c.ρ c.Λ c.μ c.use) hsize
    (fun j => ⟨hPolyBound j, hYSpec20 j⟩) (fun _ _ => hDiffHas)
  obtain ⟨linForm2, hq5⟩ := (FinalAssembly2.isUnit_prime_natCast_witt (K := PrimeCoordinates.PrimeFieldClosure p) hq hpq).exists_right_inv
  let z' : Ext ι Φ Ψ → ResidueClosureWittVectors p := fun l => linForm2 ^ e l * σ (Y l)
  have hzPrimeDef : ∀ l, z' l = linForm2 ^ e l * σ (Y l) := fun _ => rfl
  have hz' : ∀ l, (q : ResidueClosureWittVectors p) ^ e l * z' l = σ (Y l) := fun l => by
    rw [hzPrimeDef, ← mul_assoc, ← mul_pow, hq5, one_pow, one_mul]
  have hK := hVanish2 z' hz'
  have hFactorUnit : IsUnit linForm2 := ⟨⟨linForm2, q, by rw [mul_comm]; exact hq5, hq5⟩, rfl⟩
  have hσ' : IsUnit (σ M0 * σ H.M * σ Θ * σ H.U) := by simpa only [hM', map_mul] using hSigmaLeM
  have hSigmaMZeroUnit : IsUnit (σ M0) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hSigmaMUnit : IsUnit (σ H.M) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hσ'))
  have hSigmaLeThetaPow : IsUnit (σ Θ) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hσ')
  have hkk' : k < k' := by simp only [hk', degreeScale2]; nlinarith
  have hELocal : ∀ f, c.E + c.lam f ≤ 10 * k ^ 3 := fun f => by
    have := c.size.2.1; have := (c.lead f).1.2.2.2; linarith
  have hLambdaAux4 : ∀ f, 10 * k ^ 3 - c.E - c.lam f + c.lam f = 10 * k ^ 3 - c.E := fun f =>
    Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith [hELocal f]))
  have hMapEqSum : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤
      (((10 * k ^ 3 : ℕ) : ℝ) - c.E - c.lam f + c.mu f ψ) * t := by
    intro f ψ
    show (N f ψ : ℝ) * t ≤ _
    refine mul_le_mul_of_nonneg_right ?_ hPos12
    have hm : ((min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ c.mu f ψ := by exact_mod_cast min_le_left _ _
    show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.sub_sub, Nat.cast_sub (hELocal f), Nat.cast_add]
    linarith
  have hTau9 : τ (.inr (.inl 1)) = t := by
    show (if (1 : Fin 4) = 1 then t else 1 / 4) = t
    rw [if_pos rfl]
  refine ⟨p, hp, σ, linForm2 ^ i, hFactorUnit.pow i, hSigmaMZeroUnit, hkk'.trans hkp, ?_⟩
  intro P hP
  obtain ⟨R, hRSpec12, hExpEq⟩ := hLiftAux22 p n k k' (10 * k ^ 3) c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use τ t P hn
    hkBound9 hPos12 (fun l => rfl) hTau9 hMapEqSum hP.1 hP.2
  have h0 := hK _ hRSpec12
  set traceOrthogonalCenter : ι → ResidueClosureWittVectors p := fun l => (linForm2 ^ i) ^ c.w l * σ (c.z l) with hzAux
  have hzPrimeInl : (fun l => z' (.inl l)) = traceOrthogonalCenter := funext fun l => by
    show linForm2 ^ e (.inl l) * σ (Y (.inl l)) = (linForm2 ^ i) ^ c.w l * σ (c.z l)
    rw [(hYInitial l).1, (hYInitial l).2, ← pow_mul, mul_comm (c.w l) i]
  obtain ⟨hb1, -, hBBound, hProductEstimate⟩ := hBaseBounds p n k ι κ c.ρ traceOrthogonalCenter hn
  obtain ⟨hB1, -, -, -⟩ := hBaseBounds p n k (Ext ι Φ Ψ) κ (fun j => rename Sum.inl (c.ρ j)) z' hn
  have hLimit4 : ∀ R' : CombinationSystem p n ι, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ => n) z' (extend2 p n R') =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter R' := fun R' => by rw [hProductEstimate, hzPrimeInl]
  have hw : ∀ (f : MvPolynomial ι ℤ) (D : ℕ), f.IsWeightedHomogeneous c.w D →
      aeval traceOrthogonalCenter f = (linForm2 ^ i) ^ D * σ (aeval c.z f) := fun f D hf => by
    rw [FinalAssembly2.map_aeval_int]
    exact FinalAssembly2.aeval_weighted_scaling c.w (linForm2 ^ i) (fun l => σ (c.z l)) f D hf
  have hRhoPos : ∀ j, aeval traceOrthogonalCenter (c.ρ j) = 0 := fun j => by
    obtain ⟨⟨D, hD⟩, hz⟩ := c.rel j
    rw [hw _ D hD.2.2.1, hz, map_zero, mul_zero]
  have hBLambdaNonneg : ∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (frobeniusSymbol p n (c.Λ f)) =
      ((linForm2 ^ i) ^ c.lam f * σ (aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) := fun f => by
    rw [hb1, hw _ _ (c.lead f).1.2.2.1]
  have hbCast : ∀ f, ∀ ψ ∈ c.use f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (frobeniusSymbol p n (c.μ f ψ)) =
      ((linForm2 ^ i) ^ c.mu f ψ * σ (aeval c.z (c.μ f ψ))).coeff 0 ^ p ^ (n - 1) := fun f ψ hψ => by
    rw [hb1, hw _ _ (c.term f ψ hψ).1.2.2.1]
  have hrel : ∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (frobeniusSymbol p n (c.Λ f)) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter P = ∑ ψ ∈ c.use f,
        ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (frobeniusSymbol p n (c.μ f ψ)) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (R f ψ) := fun f => by
    have := hBBound hRhoPos _ (hExpEq f)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at this
    simpa only [map_mul] using this
  rw [map_mul, map_sum] at h0
  simp only [map_sum, map_mul, hB1, aeval_X, hLimit4] at h0
  have hUnit10 : IsUnit (z' (.inr (.inl 1))) := by rw [hzPrimeDef, hYComparison]; exact (hFactorUnit.pow _).mul hSigmaMUnit
  have hsum : ∑ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (R f ψ) = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (ArithmeticCore.NumberFields.CoordDual.FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 hUnit10))
    · exact h
  have hPointwise : ∀ f, ∑ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (R f ψ) = (linForm2 ^ ((10 * k ^ 3 - c.E) * i) *
        σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter P := by
    intro f
    have hsplit : ∀ ψ ∈ c.use f, (z' (.inr (.inr (.inr (f, ψ, false))))).coeff 0 ^ p ^ (n - 1) =
        (linForm2 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * σ (H.y f)).coeff 0 ^ p ^ (n - 1) *
          ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) traceOrthogonalCenter (frobeniusSymbol p n (c.μ f ψ)) := by
      intro ψ hψ
      rw [hbCast f ψ hψ, ← mul_pow, ← WittVector.mul_coeff_zero, hzPrimeDef, (hYSpec19 f ψ).1, (hYSpec19 f ψ).2 hψ,
        min_eq_left (c.term f ψ hψ).1.2.2.2, add_mul, pow_add, ← pow_mul, map_mul, mul_comm (c.mu f ψ) i]
      congr 2
      ring
    have heq : linForm2 ^ ((10 * k ^ 3 - c.E) * i) = linForm2 ^ ((10 * k ^ 3 - c.E - c.lam f) * i) * (linForm2 ^ i) ^ c.lam f := by
      rw [← pow_mul, ← pow_add, mul_comm i, ← add_mul, hLambdaAux4 f]
    rw [Finset.sum_congr rfl fun ψ hψ => by rw [hsplit ψ hψ, mul_assoc], ← Finset.mul_sum, ← hrel f, hBLambdaNonneg f,
      ← mul_assoc, ← mul_pow, ← WittVector.mul_coeff_zero, heq, map_mul]
    congr 3
    ring
  rw [Finset.sum_congr rfl fun f _ => hPointwise f, ← Finset.sum_mul] at hsum
  have hFrob2 : ∑ f, (linForm2 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 ^ p ^ (n - 1) =
      ((linForm2 ^ ((10 * k ^ 3 - c.E) * i) * σ Θ).coeff 0) ^ p ^ (n - 1) := by
    rw [hΘ, map_sum, Finset.mul_sum]
    rw [show ((∑ f, linForm2 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0) =
      ∑ f, (linForm2 ^ ((10 * k ^ 3 - c.E) * i) * σ (H.y f * aeval c.z (c.Λ f))).coeff 0 from
        map_sum (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) _ _]
    rw [sum_pow_char_pow]
  rw [hFrob2] at hsum
  rcases mul_eq_zero.mp hsum with h | h
  · exact absurd h (pow_ne_zero _ (ArithmeticCore.NumberFields.CoordDual.FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 ((hFactorUnit.pow _).mul hSigmaLeThetaPow)))
  · exact h

end ArithmeticCore.Flat
