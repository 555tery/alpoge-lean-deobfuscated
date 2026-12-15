/- Reading edition
Bounds houses of determinants and signed minors by factorial estimates and combines these
bounds with auxiliary hypotheses to construct the required pair of minors.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements
import P.ExplicitBounds.V.VectorHeightAndFrameNormProperties

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore


section Field
variable {F : Type} [Field F] [NumberField F]

theorem house_prod_le_prod_house {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem house_det_le_factorial_mul_pow2 {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_prod_le_prod_house _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem coe_signed_minor {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((signedMaximalMinor y j : 𝓞 F) : F) = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [signedMaximalMinor, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

theorem house_signed_minor_le {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ) (hE : ∀ b i, house (y b i) ≤ E)
    (j : Fin N) : house (signedMaximalMinor y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold signedMaximalMinor
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipColumn j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipColumn j i))) :=
              house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipColumn j i))) := by
      rw [h1, one_mul]
    _ ≤ _ := house_det_le_factorial_mul_pow2 _ E fun b i => hE b _

end Field

theorem minor_pair_data_of_auxiliary_bounds (hMN : CofactorsProportionalToNormal) (hPairSelection :
    HeightControlledByTwoCoords) (hP : TwoTermGcdReduction) :
    MinorPairDataExistence importedKappa27 := by
  intro N q d t u hN F _ _ hd B y hy J hJAux hBound ξ hξ hOrth hXiAux
  obtain ⟨hHeightSmul, -, -, -, hint, -, hHeightBound, -⟩ := height_and_frame_norm_properties
  have hcoe : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) j := coe_signed_minor y
  obtain ⟨μ, hμ, hCoordScale⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ hOrth
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at hCoordScale
  have hCoeEqX : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have hXEqSmul : X = μ • ξ := funext fun j => by simp [hCoordScale j]
  have hXNeZero : X ≠ 0 := by rw [hXEqSmul]; exact smul_ne_zero hμ hξ
  have hHeightXEq : absoluteLogProjectiveHeight X = absoluteLogProjectiveHeight ξ := by rw [hXEqSmul]; exact hHeightSmul F N ξ μ hμ
  obtain ⟨j₁, j₂, hj, hX1, hPairProp⟩ := hPairSelection N F hN X hXNeZero
  have hResNeZero : signedMaximalMinor y j₁ ≠ 0 := fun h => hX1 (by simpa [h] using (hCoeEqX j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, haBound, hJ, hMBound, hFactorRelation, hr1, hRelSecond, hBezout, hcc, hPolyWitness, hg, hnorm⟩ :=
    hP d F hd (signedMaximalMinor y j₁) (signedMaximalMinor y j₂) hResNeZero
  have hPairVecEq : (![((signedMaximalMinor y j₁ : 𝓞 F) : F), ((signedMaximalMinor y j₂ : 𝓞 F) : F)] : Fin 2 → F) = ![X j₁, X j₂] := by
    rw [hCoeEqX, hCoeEqX]
  obtain ⟨H, hH⟩ : ∃ H, H = absoluteLogProjectiveHeight (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [hPairVecEq, ← hH] at hPolyWitness hnorm
  rw [← hH] at hPairProp
  obtain ⟨S, hS⟩ : ∃ S, S = discLogBound F d := ⟨_, rfl⟩
  rw [← hS] at hPolyWitness hnorm hg hFactorRelation
  have hdPos : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := (hHeightBound F 0 0 (fun _ _ => 0) ∅).1
  have hLogMaxNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (le_max_left _ _)
  have hOneLeFactor : 1 ≤ matrixDiscriminantHeight B := by unfold matrixDiscriminantHeight; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold discLogBound; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSUpper : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B := by
    rw [hS]; unfold discLogBound importedKappa3 matrixDiscriminantHeight; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log
          (matrixFamilyHouse B) by linarith) h0
    linarith
  have hc : ((importedKappa27 N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold importedKappa27; push_cast; ring
  rw [hc] at hBound
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at hBound
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hDSuccSqLeP : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) hDSuccSqLeP
  have hJPos : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) hOneLeFactor (by norm_num)
        (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hProductLeP : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hProductLeJ : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * matrixDiscriminantHeight B := by ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * matrixDiscriminantHeight B ≤
        64 * P * matrixDiscriminantHeight B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * matrixDiscriminantHeight B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) hJPos.le
  obtain ⟨logBound, hLogBoundDef⟩ : ∃ logBound : ℝ, logBound = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y :=
      ⟨_, rfl⟩
  have hOneLeFactorial : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hLogBoundNonneg : 0 ≤ logBound := by
    rw [hLogBoundDef]; exact add_nonneg (Real.log_nonneg hOneLeFactorial) (mul_nonneg (Nat.cast_nonneg _) hYNonneg)
  have hHouseYBound : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := hJAux b i
    rw [← hY] at h1
    unfold HeightElimination.logHouse at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have hHouseXBound : ∀ j, house (X j) ≤ Real.exp logBound := fun j => by
    rw [hX]
    refine (house_signed_minor_le _ _ hHouseYBound j).trans (le_of_eq ?_)
    rw [hLogBoundDef, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, HeightElimination.logHouse (signedMaximalMinor y j) ≤ logBound := fun j => by
    unfold HeightElimination.logHouse
    rw [hCoeEqX]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp logBound)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hHouseXBound j))
      _ = logBound := by rw [max_eq_right (Real.one_le_exp hLogBoundNonneg), Real.log_exp]
  have hHLeLogBound : H ≤ logBound := by
    rw [hH]
    refine hint F 2 _ logBound (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact hCoeEqX j₁ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₁)
      · show IsIntegral ℤ (X j₂)
        exact hCoeEqX j₂ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₂)
    · intro k
      fin_cases k
      · exact hHouseXBound j₁
      · exact hHouseXBound j₂
  have E2 : logBound + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeFactorial)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) =
            (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hJPos.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * matrixDiscriminantHeight B :=
          le_mul_of_one_le_right (by positivity) hOneLeFactor
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B ≤ 16 * P * matrixDiscriminantHeight B := by gcongr
      have hFactorialMulNonneg : 0 ≤ (N.factorial : ℝ) * matrixDiscriminantHeight B := by positivity
      have h7 : 0 ≤ P * matrixDiscriminantHeight B := mul_nonneg hP0 (by linarith)
      linarith
    rw [hLogBoundDef]
    linarith
  have hJStrictUpper : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [hHeightXEq.symm] at hXiAux
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le hXiAux hPairProp
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have hFourDSLeH : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) <
        H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hSLeDiv : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ defaultVariableWeight N q d t := by
    have : N + 1 ≤ defaultVariableWeight N q d t := by unfold defaultVariableWeight; omega
    exact_mod_cast this
  have hDivJMulJ : H / J * J = H := div_mul_cancel₀ H hJPos.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀], HeightElimination.logHouse x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J :=
      fun x hx => by
    rw [mul_assoc, hDivJMulJ]
    have h1 := hPolyWitness x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have hListHeightBound : ∀ x ∈ [a, cc, s₀, t₀], HeightElimination.logHouse x ≤ (defaultVariableWeight N q d t : ℝ) * J := fun x hx => by
    have h1 := hPolyWitness x hx
    have h2 := mul_le_mul_of_nonneg_right hwb hJPos.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 hMBound) hResNeZero hr1
  refine ⟨j₁, j₂, haBound, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { hIndexNe4 := hj
      hShiftLe3 := hJ
      hM0NeZero := hMBound
      mZeroHeightLe := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B ≤ 16 * P * matrixDiscriminantHeight B := by gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * matrixDiscriminantHeight B := by positivity
        have h3 : 0 ≤ P * matrixDiscriminantHeight B := mul_nonneg hP0 (by linarith)
        linarith
      hFirstEq3 := hr1
      hCombEq := hRelSecond
      bezoutIdentity := hBezout
      hgNeZero2 := hg0
      ccNeZero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) =
            ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div hJPos]
        exact hJStrictUpper
      h_le := by rw [div_le_iff₀ hJPos]; linarith
      haHeight := hsize a (by simp)
      ccHeightLe := hsize cc (by simp)
      hgHeight := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      sZeroHeightLe := hListHeightBound s₀ (by simp)
      tZeroHeightLe := hListHeightBound t₀ (by simp)
      norm := by
        rw [mul_assoc, hDivJMulJ]
        have := mul_le_mul_of_nonneg_right hOneLeD hS0
        linarith }

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
