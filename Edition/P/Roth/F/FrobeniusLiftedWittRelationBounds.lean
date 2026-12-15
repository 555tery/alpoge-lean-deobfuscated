/- Reading edition
Combines lifted signed minor relations, Frobenius compatibility with evaluation, and
weight estimates to establish a conditional reduction for Witt polynomial relations.
-/

module
public import P.Roth.W.WittWeightProductsAndSubstitutions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WittWeightEstimates

private theorem kappa22_weight_bounds {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * relationMultiplierWeightBound N q d t ≤ totalSize N q d t u ∧
    d * (relationDegree N q d t + relationMultiplierWeightBound N q d t) ≤ totalSize N q d t u ∧
    d * (relationDegree N q d t + degreeProduct N q d t + relationMultiplierWeightBound N q d t) + d *
        minorRelationWeightBound N (wittLength N q t) (degreeProduct N q d t) +
      d * importedOrder N q d t ≤ halfRelationWeightBound N q d t u ∧
    d * ((N + 1) * importedOrder N q d t) + d * (relationDegree N q d t + importedOrder N q d t) ≤ halfRelationWeightBound N q d t u ∧
    importedOrder N q d t ≤ totalSize N q d t u ∧ rankBound2 N t ≤ totalSize N q d t u ∧ 1 ≤ totalSize N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + wittLength N q t + rankBound2 N t + heightParam2 N q d t +
      relationDegree N q d t + approxDenominator N q d t + maxExponent2 N q t +
    degreeProduct N q d t + importedOrder N q d t + degreeIncrement N q d t u + degreeSeq N q d t u (d + 1) +
        slotDegreeBound N q d t u (d + 1) +
    heightCap N q d t + controlCount N q t + 10 := ⟨_, rfl⟩
  have hk : totalSize N q d t u = S ^ 8 := by rw [hS]; rfl
  have hHalfPowEightEq : halfRelationWeightBound N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hTenLeS : 10 ≤ S := by omega
  have hNLeS : N ≤ S := by omega
  have hDLeS : d ≤ S := by omega
  have hTS : relationDegree N q d t ≤ S := by omega
  have hKappaFourteenLeS : degreeProduct N q d t ≤ S := by omega
  have hKappaSixteenLeS : importedOrder N q d t ≤ S := by omega
  have hKappaTenLeS : wittLength N q t ≤ S := by omega
  have hrS : rankBound2 N t ≤ S := by omega
  have hA1 : 1 ≤ heightParam2 N q d t := by unfold heightParam2; omega
  have hKappaProductBound : relationDegree N q d t * (approxDenominator N q d t + 1) ≤ degreeIncrement N q d t u := by
    unfold degreeIncrement
    have h1 : relationDegree N q d t * (approxDenominator N q d t + 1) ≤
        2 * relationDegree N q d t * (2 * heightParam2 N q d t * approxDenominator N q d t + 2 * heightParam2 N q d t) +
            relationDegree N q d t +
          2 * importedOrder N q d t * N := by
      have hKappaThirteenLe : approxDenominator N q d t ≤ 2 * heightParam2 N q d t * approxDenominator N q d t +
          2 * heightParam2 N q d t := by
        have : approxDenominator N q d t ≤ heightParam2 N q d t * approxDenominator N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : relationDegree N q d t * (approxDenominator N q d t + 1) ≤
          relationDegree N q d t * (2 * heightParam2 N q d t * approxDenominator N q d t + 2 * heightParam2 N q d t) +
              relationDegree N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hKappaThirteenLe) _
      have hScaledKappaProductBound : relationDegree N q d t * (2 * heightParam2 N q d t * approxDenominator N q d t +
          2 * heightParam2 N q d t) ≤
          2 * relationDegree N q d t * (2 * heightParam2 N q d t * approxDenominator N q d t + 2 * heightParam2 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : relationDegree N q d t * (approxDenominator N q d t + 1) + degreeProduct N q d t + maxExponent2 N q t +
      controlCount N q t + 4 ≤ S := by omega
  have hLeSFourth : relationMultiplierWeightBound N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hBounded3 : minorRelationWeightBound N (wittLength N q t) (degreeProduct N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : importedKappa2 (wittLength N q t) (degreeProduct N q d t) = importedOrder N q d t := rfl
    unfold minorRelationWeightBound
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNLeS) (by omega)) (by omega)
  have hTenMulFourthLeFifth : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ hTenLeS
  have hTenMulCubeLeFourth : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ hTenLeS
  have hTenMulSqLeCube : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ hTenLeS
  have hThousandMulFifthLeEighth : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left hTenLeS 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have hSLeEighth : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * relationMultiplierWeightBound N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hDLeS hLeSFourth
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (relationDegree N q d t + relationMultiplierWeightBound N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hDLeS (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfPowEightEq, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (relationDegree N q d t + degreeProduct N q d t + relationMultiplierWeightBound N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hDLeS (by omega)
    have h2 : d * minorRelationWeightBound N (wittLength N q t) (degreeProduct N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul hDLeS hBounded3
    have h3 : d * importedOrder N q d t ≤ S * S := Nat.mul_le_mul hDLeS hKappaSixteenLeS
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfPowEightEq, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * importedOrder N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hDLeS (Nat.mul_le_mul (by omega) hKappaSixteenLeS)
    have h2 : d * (relationDegree N q d t + importedOrder N q d t) ≤ S * (S + S) := Nat.mul_le_mul hDLeS (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hKappaSixteenLeS.trans hSLeEighth
  · rw [hk]; exact hrS.trans hSLeEighth
  · rw [hk]; exact (by omega : 1 ≤ S).trans hSLeEighth

section WeightSection
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

private theorem frobeniusLift_C {K : Type} [Field K] {κ : Type} (dep : κ →
    ℕ) (c : K) : wittFrobeniusSubstitution p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_signedMinor {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : VariableIndex2 N q d (rankBound2 N t) => (l, i)) (signedMinor2 (N := N) (q :=
        q) (d := d) (r₁ := rankBound2 N t) R j)) =
      signedMaximalMinor4 K (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j := by
  rw [signedMinor2, signedMaximalMinor4, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

private theorem frobeniusLift_mem_relationSpace_of_spec (hSumBound : SpecializedRelationSpaceMembership) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ totalSize N q d t u) :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ : PrimeCoordinates.PrimeFieldClosure p) *
        signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₁ -
            X (VariableIndex2.g, i) * X (VariableIndex2.a, i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
                (wittLength N q t + 1) (totalSize N q d t u)
              (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) ∧
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ : PrimeCoordinates.PrimeFieldClosure p) *
        (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₂ +
            C (shiftCoeff2 : PrimeCoordinates.PrimeFieldClosure p) * signedMaximalMinor4
                (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
                VariableIndex2 N q d (rankBound2 N t)), i)) j₁) - X (VariableIndex2.g, i) * X (VariableIndex2.oneFour,
                i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
              (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) := by
  have key := fun x => hSumBound N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [presentationRelations, relationFamily2, map_rename_signedMinor]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [presentationRelations, relationFamily2, map_rename_signedMinor]

end WeightSection

section SlotSection
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

private theorem frobeniusLift_mem_relationSpace_mul_weight (hN : 2 ≤ N) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hr1 : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) *
        signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₁ - X (VariableIndex2.g, i) * X (VariableIndex2.a,
        i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)))
    (hR5 : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) *
        (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₂ + C (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
        signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₁) -
        X (VariableIndex2.g, i) * X (VariableIndex2.oneFour, i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
            (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g, i)) ^ δ *
            aeval ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)),
                wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour,
                i))] (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) h) -
      C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ * wittFrobeniusSubstitution p (fun _ :
          VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (aeval ![signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
          ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₁,
          signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
          VariableIndex2 N q d (rankBound2 N t)), i)) j₂] h) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) *
              weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, frobeniusLift_C] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, frobeniusLift_C, frobeniusLift_C] at hR5
  have hIdentity5 : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMaximalMinor4
      (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
      (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
      ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] h) =
      aeval ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
          (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
          (rankBound2 N t)), i)) j₁), wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
          (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
          (rankBound2 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) ((![signedMaximalMinor4
        (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
        (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
        ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] : Fin 2 →
        MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) =
        ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
            (rankBound2 N t)), i)) j₁), wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
            (rankBound2 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_shearBinaryForm, hIdentity5, ← aeval_mul_of_isHomogeneous hh, ← aeval_mul_of_isHomogeneous hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ weightAtMost p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
      fun l => frobeniusLift_X_mem_weightAtMost_one (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p))
      (wittLength N q t) l
  refine mem_mul_weightAtMost_of_le2 _ (aeval_sub_aeval_mem_mul_weightAtMost (b := 0) (c := (N : ℝ) + 1) _ _ _ (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_mul_weightAtMost_of_mem2 _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
          i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
            VariableIndex2 N q d (rankBound2 N t)), i)) j₁) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
          i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₁) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)),
              i)) j₁) - wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
              i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_mul_weightAtMost_of_mem2 _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
          i)) * (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i))) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
            VariableIndex2 N q d (rankBound2 N t)), i)) j₂) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
          i)) * (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i))) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * (wittFrobeniusSubstitution p (fun _ :
              VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)),
              i)) j₂) + C (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₁)) -
            wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
                i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i))) +
          (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) • (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
              (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
              VariableIndex2 N q d (rankBound2 N t)), i)) j₁) -
            wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
                i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
                wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hR5) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
        i)) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)) ∈ _
      exact mem_weightAtMost_of_le5 (mul_mem_weightAtMost (hX1 _) (hX1 _)) (by linarith)
    · show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
        i)) * (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_weightAtMost_of_le5 (mul_mem_weightAtMost (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₁) ∈ _
      exact mem_weightAtMost_of_le5 (mul_mem_weightAtMost (C_mem_weightAtMost4 le_rfl _)
          (frobeniusLift_signedMinorPoly_mem_weight (wittLength N q t) N _ j₁)) (by linarith)
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
        VariableIndex2 N q d (rankBound2 N t)), i)) j₂) ∈ _
      exact mem_weightAtMost_of_le5 (mul_mem_weightAtMost (C_mem_weightAtMost4 le_rfl _)
          (frobeniusLift_signedMinorPoly_mem_weight (wittLength N q t) N _ j₂)) (by linarith)

end SlotSection

private theorem weightAtLeast_anti {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtLeast p dep K ω x) (h : y ≤ x) : Q ∈ weightAtLeast p dep K ω y :=
  mem_weightedDegGeOne.2 fun a ha => h.trans (mem_weightedDegGeOne.1 hQ a ha)

private theorem vanishingOrderSubmodule_anti {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ firstCoordinateWeightAtLeast p K m N x) (h :
        y ≤ x) : Q ∈ firstCoordinateWeightAtLeast p K m N y := by
  rw [firstCoordinateWeightAtLeast, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem slotMatrix_det_coeff_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [inverseMappedMatrix, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem frobeniusLift_aeval {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    wittFrobeniusSubstitution p dep K (aeval f h) = aeval (fun j => wittFrobeniusSubstitution p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem witt_relation_weight_bound {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
        Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (hNondegeneracy : SpecializedRelationSpaceMembership)
    (hKappaLower : 1 ≤ totalSize N q d t u) (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ importedOrder N q d t) {δ₁ : ℝ}
    (hAux : ∏ i, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
        i)) ^ relationDegree N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMaximalMinor4
        (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
        (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
        ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] (h i)) ∈
      (multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t + 1) (totalSize N q d t u)
          (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
              weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) 1 δ₁) :
    energyGProductLift p N q d t * binaryPolynomialProductLift p N q d t (fun i => shearBinaryForm (shiftCoeff2 :
        (PrimeCoordinates.PrimeFieldClosure p)) (h i)) ∈
      (multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t + 1) (totalSize N q d t u)
          (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
              weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) 1
        (max (δ₁ + d * importedOrder N q d t) (0 + d * ((N + 1) * importedOrder N q d t) + d * (relationDegree N q d t +
            importedOrder N q d t))) := by
  classical
  have hIndexedBound := fun i => frobeniusLift_mem_relationSpace_of_spec hNondegeneracy σ B matrixIndex M M₀
      shiftCoeff2 j₁ j₂ i hKappaLower
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ weightAtMost p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
      fun l => frobeniusLift_X_mem_weightAtMost_one (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p))
      (wittLength N q t) l
  have hKappaNonneg : (0 : ℝ) ≤ importedOrder N q d t := Nat.cast_nonneg _
  have hSizeNonneg2 : (0 : ℝ) ≤ relationDegree N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hDeltaUpper : ∀ i, (δ i : ℝ) ≤ importedOrder N q d t := fun i => by exact_mod_cast hle i
  have secondStandardForm : energyGProductLift p N q d t = ∏ i, wittFrobeniusSubstitution p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.energy, i)) ^ relationDegree N q d t * wittFrobeniusSubstitution p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.g, i)) ^ importedOrder N q d t := by
    simp only [energyGProductLift, map_prod, map_mul, map_pow]
  have hEvalEq : binaryPolynomialProductLift p N q d t (fun i => shearBinaryForm (shiftCoeff2 :
      (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      ∏ i, aeval (fun j => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) ((![X (VariableIndex2.a, i),
          X (VariableIndex2.oneFour, i)] : Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j))
        (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) := by
    simp only [binaryPolynomialProductLift, map_prod, frobeniusLift_aeval]
  have eA : ∀ i, (fun j => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) ((![X (VariableIndex2.a, i),
      X (VariableIndex2.oneFour, i)] : Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) =
      ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)),
          wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at hEvalEq
  rw [secondStandardForm, hEvalEq, ← Finset.prod_mul_distrib]
  have eT : ∀ i, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
      i)) ^ relationDegree N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g, i)) ^ importedOrder N q d t *
      aeval ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)),
          wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour,
          i))] (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
          i)) ^ relationDegree N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
          i)) ^ (importedOrder N q d t - δ i)) *
      (wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g, i)) ^ δ i *
        aeval ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)),
            wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour,
            i))] (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i))) := by
    intro i
    have e : wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g, i)) ^ importedOrder N q d t =
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
            i)) ^ (importedOrder N q d t - δ i) * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d
            (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
            i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1 := fun i => wittFrobeniusSubstitution p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.g, i)) ^ δ i *
    aeval ![wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.a, i)),
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour,
        i))] (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) with hα
  set β : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1 := fun i => C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i *
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMaximalMinor4
        (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
        (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
        ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] (h i)) with hβ
  set hMulBound6 : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d
      (rankBound2 N t) × Fin d => wittLength N q t + 1 := fun i => wittFrobeniusSubstitution p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.energy, i)) ^ relationDegree N q d t *
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
        i)) ^ (importedOrder N q d t - δ i) with hP1
  have hAlphaBound2 : ∀ i, α i ∈ weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * importedOrder N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree_le (p := p) (ω := 1) ![wittFrobeniusSubstitution p (fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (VariableIndex2.a, i)), wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.oneFour, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i))
      (isHomogeneous_shearBinaryForm _ (hhom i)).totalDegree_le
    refine mem_weightAtMost_of_le5 (mul_mem_weightAtMost (frobeniusLift_X_pow_mem_weightAtMost (wittLength N q t) _ (δ i)) h1) ?_
    nlinarith [hDeltaUpper i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hBeta2 : ∀ i, β i ∈ weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * importedOrder N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree_le (p := p) (ω := 1) (fun j =>
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) ((![signedMaximalMinor4
        (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
        (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
        ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
            (rankBound2 N t)), i)) j₁) ∈ _
          exact frobeniusLift_signedMinorPoly_mem_weight (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (wittLength N q t) N _ j₁
        · show wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMaximalMinor4
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
            (rankBound2 N t)), i)) j₂) ∈ _
          exact frobeniusLift_signedMinorPoly_mem_weight (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p))
              (wittLength N q t) N _ j₂) (h i) (hhom i).totalDegree_le
    rw [← frobeniusLift_aeval] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_weightAtMost_of_le5 (mul_mem_weightAtMost (pow_mem_weight_le (C_mem_weightAtMost4 le_rfl (M₀ :
        (PrimeCoordinates.PrimeFieldClosure p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ importedOrder N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hDeltaUpper i) hN1 (Nat.cast_nonneg _) hKappaNonneg
    nlinarith
  have hdiff := prod_sub_prod_mem_mul_weightAtMost (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
      (wittLength N q t + 1) (totalSize N q d t u) (specializedWittRelations p N q d t σ B matrixIndex M M₀
      shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (importedOrder N q d t :
      ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hKappaNonneg)
    (fun i _ => mem_mul_weightAtMost_of_le2 _ (frobeniusLift_mem_relationSpace_mul_weight hN σ B matrixIndex
        M M₀ shiftCoeff2 j₁ j₂ i (hIndexedBound i).1 (hIndexedBound i).2 (h i) (hhom i))
      (by nlinarith [hDeltaUpper i]))
    (fun i _ => hAlphaBound2 i) (fun i _ => hBeta2 i)
  have hProdWeight : ∏ i, hMulBound6 i ∈ weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
      wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ _i : Fin d, ((relationDegree N q d t :
      ℝ) + importedOrder N q d t)) :=
    prod_mem_weightAtMost_sum4 _ _ _ fun i _ => mem_weightAtMost_of_le5 (mul_mem_weightAtMost
        (frobeniusLift_X_pow_mem_weightAtMost (wittLength N q t) _ _)
      (frobeniusLift_X_pow_mem_weightAtMost (wittLength N q t) _ _)) (by
        have : ((importedOrder N q d t - δ i : ℕ) : ℝ) ≤ importedOrder N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have hSumConstFin : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumConstFin] at hProdWeight
  rw [hSumConstFin] at hdiff
  have e2 : (∏ i, hMulBound6 i) * ∏ i, α i = (∏ i, hMulBound6 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p (fun _ :
          VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
          (X (VariableIndex2.g, i)) ^ (importedOrder N q d t - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
            i)) ^ relationDegree N q d t *
          wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMaximalMinor4
              (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
              VariableIndex2 N q d (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] (h i)) := by
    have : (∏ i, hMulBound6 i) * ∏ i, β i = (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i *
        wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.g,
        i)) ^ (importedOrder N q d t - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
            wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
            i)) ^ relationDegree N q d t * wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d
            (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (aeval ![signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₁,
            signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' :
            VariableIndex2 N q d (rankBound2 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_submodule_mul_of_le4 le_sup_right (weightAtMost_mono13 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_mul_weightAtMost_left2 _ hProdWeight hdiff)
  · have hQ : ∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p (fun _ :
      VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
      (X (VariableIndex2.g, i)) ^ (importedOrder N q d t - δ i)) ∈
        weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ _i : Fin d, (importedOrder N q d t : ℝ)) :=
      prod_mem_weightAtMost_sum4 _ _ _ fun i _ => mem_weightAtMost_of_le5 (mul_mem_weightAtMost (pow_mem_weight_le
          (C_mem_weightAtMost4 le_rfl (M₀ : (PrimeCoordinates.PrimeFieldClosure p))) (δ i))
        (frobeniusLift_X_pow_mem_weightAtMost (wittLength N q t) _ _)) (by
          have : ((importedOrder N q d t - δ i : ℕ) : ℝ) ≤ importedOrder N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [hSumConstFin] at hQ
    exact mem_mul_weightAtMost_of_le2 _ (mul_mem_mul_weightAtMost_left2 _ hQ hAux) (le_max_left _ _)

theorem witt_relation_reduction_of_lifts : WeightedRelationMembershipAssembly := by
  intro hAuxiliaryPolynomials chart hRefinement hBridgeExists hNondegeneracy hSize hDiv
  intro N q d t u hN hd p _ hp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMBound hMLower c h' hc hh'
  classical
  obtain ⟨n1, hFirstBound4, sampleDegrees, hPeriod2, hNKappaNonneg, hProd5, hKUpper3⟩ := kappa22_weight_bounds (N :=
      N) (q := q) (d := d) (t := t) (u := u) hN hd
  have hSizeNonneg2 : (0 : ℝ) ≤ relationDegree N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ wittLength N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ rankBound2 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ rankBound2 N t := Nat.one_le_iff_ne_zero.2 (by unfold rankBound2 baseScale3; positivity)
  have hKappaTwelveBound : (4 * wittLength N q t + 1) * (wittLength N q t + 1) * (rankBound2 N t + 1) ≤
      relationDegree N q d t := by unfold relationDegree; omega
  have hTm : ((4 * wittLength N q t + 1) * (wittLength N q t + 1) * (rankBound2 N t + 1) :
      ℝ) ≤ relationDegree N q d t := by exact_mod_cast hKappaTwelveBound
  have hFourLe : (4 * wittLength N q t + 1 : ℝ) ≤ relationDegree N q d t := by
    have h1 : 4 * wittLength N q t + 1 ≤ (4 * wittLength N q t + 1) * ((wittLength N q t + 1) * (rankBound2 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hKappaTwelveBound
  have hKappaQuadLower : (wittLength N q t + 1) * (wittLength N q t + 2) ≤ relationDegree N q d t := by
    have h1 : wittLength N q t + 2 ≤ (4 * wittLength N q t + 1) * (rankBound2 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (wittLength N q t), Nat.zero_le (wittLength N q t * rankBound2 N t)]
    have h2 : (wittLength N q t + 1) * (wittLength N q t + 2) ≤ (4 * wittLength N q t + 1) * (wittLength N q t +
        1) * (rankBound2 N t + 1) :=
      calc _ ≤ (wittLength N q t + 1) * ((4 * wittLength N q t + 1) * (rankBound2 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans hKappaTwelveBound
  have hb : 8 * (q + 1) * N ≤ 2 ^ logSizeBound3 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((logSizeBound3 N q + 1) * N) ≤ 2 ^ auxCount3 N q := by
    have e : 2 ^ auxCount3 N q = 2 ^ logSizeBound3 N q * 2 ^ N * 2 ^ ((logSizeBound3 N q + 1) * N) := by
      rw [auxCount3, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ hP0Ne hPolySpec hIndexBound3 hRefinementAux hCoeffCondition using fun i : Fin d =>
    hAuxiliaryPolynomials p (PrimeCoordinates.PrimeFieldClosure p) N q (rankBound2 N t) (logSizeBound3 N q)
        (auxCount3 N q) (exponentScale N q t) (wittLength N q t) (relationDegree N q d t)
      (inverseMappedMatrix p N q d σ B i) (by omega) (lt_of_le_of_lt hProd5 hp) hb hc' rfl hKappaQuadLower
  have hds : ∀ i, γ i ≤ degreeProduct N q d t := by
    intro i
    have e : ((degreeProduct N q d t : ℕ) : ℝ) = N * (exponentScale N q t + 3 + (logSizeBound3 N q + 1 + 2 *
        auxCount3 N q)) * relationDegree N q d t := by
      simp only [degreeProduct, logOffset2]; push_cast; ring
    have := hIndexBound3 i
    rw [e]; linarith
  have hIndexWeightNonneg : ∀ I : WittMultiIndex fun _ : Fin N => wittLength N q t + 1, 0 ≤ indexWeight p 1 I :=
    fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : WittMultiIndex fun _ : Fin N => wittLength N q t + 1), indexWeight p 1 I ≤ 4 * (wittLength N q t : ℝ) → ∀ j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1) (matrixWittFamily p
          (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f))
          (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈ weightAtLeast p (fun _ : Fin N =>
              wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 {j})
              (exponentScale N q t * relationDegree N q d t) := by
    intro i f I hI j
    exact weightAtLeast_anti (hRefinement p (PrimeCoordinates.PrimeFieldClosure p) N _ _ (P0 i) _ _
        (slotMatrix_det_coeff_ne_zero σ B i f (hMLower i f)) (hRefinementAux i f) I hI j) (by linarith)
  have hRecover : ∀ i f (I : WittMultiIndex fun _ : Fin N => wittLength N q t + 1), indexWeight p 1 I ≤ 4 * (wittLength N q t : ℝ) →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ rankBound2 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p)
          (wittLength N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f))
              (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i))) ∈
        firstCoordinateWeightAtLeast p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N ((exponentScale N q t *
            ((∑ j, e j : ℕ) - 1 : ℝ) - logOffset2 N q) * relationDegree N q d t +
          (wittLength N q t + 1) * (rankBound2 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : indexWeight p 1 I ≤ ((4 * wittLength N q t : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := chart p (PrimeCoordinates.PrimeFieldClosure p) N (rankBound2 N t) (wittLength N q t) (4 *
        wittLength N q t) (inverseMappedMatrix p N q d σ B i f) e (P0 i) _
      (slotMatrix_det_coeff_ne_zero σ B i f (hMLower i f)) hle (hCoeffCondition i f e he hle) I hI'
    refine vanishingOrderSubmodule_anti h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have hKappaCast : (logOffset2 N q : ℝ) = logSizeBound3 N q + 2 * auxCount3 N q + 4 := by simp [logOffset2]
    rw [show ((4 * wittLength N q t : ℕ) : ℝ) = 4 * (wittLength N q t : ℝ) by push_cast; ring, hKappaCast]
    nlinarith [mul_le_mul_of_nonneg_right hE hSizeNonneg2, hTm]
  have hSqSum : ∀ i (I : WittMultiIndex fun _ : Fin N => wittLength N q t + 1) (a : Fin (N - 1) →
      WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      indexWeight p 1 I ≤ 4 * (wittLength N q t : ℝ) →
      (∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
          wittLength N q t + 1, R' ∈ weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t) ∧
        R' ∈ weightAtMost p _ _ (fun x => variableWeightBound N q d t c h' x.1) (slotHeightSeq N q d t u h' 0 / d) ∧
        energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I
            (P0 i)) - R' ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1)
            (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) *
              weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t)) ∧
      energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
            (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.squareInterp, i)) ^ relationDegree N q d t} ⊔
            relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
              weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t) ∧
      energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) 1 (relationDegree N q d t + (degreeProduct N q d t : ℝ)) := by
    intro i I a hI
    have hWeightBound := diff_mem_weight_eq I (hPolySpec i)
    have hγ' : γ i - indexWeight p 1 I ≤ degreeProduct N q d t := by linarith [hds i, hIndexWeightNonneg I]
    exact ⟨hSize N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hMLower c h' hc hh' i a _ _ hWeightBound hγ'
        (fun f j => hframe i f I hI j),
      hDiv chart N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hMLower i a _ _ hWeightBound hγ'
        (fun f e he hle => hRecover i f I hI e he hle),
      mem_weightAtMost_of_le5 (root_expansion_weight_bound i a hWeightBound) (by linarith [hIndexWeightNonneg I])⟩
  choose R' hR1 hRPrimeSpec hRAux3 using fun i I a hI => (hSqSum i I a hI).1
  have hDMulUpper : (d : ℝ) * relationMultiplierWeightBound N q d t ≤ totalSize N q d t u := by exact_mod_cast n1
  have hDMulSumUpper : (d : ℝ) * (relationDegree N q d t + relationMultiplierWeightBound N q d t) ≤
      totalSize N q d t u := by exact_mod_cast hFirstBound4
  have hStep17 : ∀ ch : Fin d → (WittMultiIndex (fun _ : Fin N => wittLength N q t + 1) × (Fin (N - 1) →
      WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
      (∀ i, indexWeight p 1 (ch i).1 ≤ 4 * (wittLength N q t : ℝ)) →
      ∏ i, energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i (ch i).2 (D p
          (PrimeCoordinates.PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t + 1) (totalSize N q d t u)
            (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
              weightAtMost p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) 1 (d * (relationDegree N q d t + (degreeProduct N q d t :
              ℝ) + relationMultiplierWeightBound N q d t)) := by
    intro ch hch
    exact wittRelationFamily_weight_bound hd σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c h' (Nat.cast_nonneg _) hDMulUpper hDMulSumUpper _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hRPrimeSpec _ _ _ _)
      (fun i => hRAux3 _ _ _ _) (fun i => (hSqSum i _ _ (hch i)).2.1) (fun i => (hSqSum i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((VariableIndex2.y x.1 x.2 : VariableIndex2 N q d (rankBound2 N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [VariableIndex2.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hAux⟩ := exists_forms_prod_mem_mul_weightAtMost (p := p) (dep :=
      (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => wittLength N q t + 1)) (K :=
      (PrimeCoordinates.PrimeFieldClosure p)) (multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t +
      1) (totalSize N q d t u) (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) 1 ⊔
              relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)))
    (fun ch : WittMultiIndex (fun _ : Fin N => wittLength N q t + 1) × (Fin (N - 1) →
        WittVector p (PrimeCoordinates.PrimeFieldClosure p)) =>
      indexWeight p 1 ch.1 ≤ 4 * (wittLength N q t : ℝ))
    (fun i => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy,
        i)) ^ relationDegree N q d t)
    (fun i ch => ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittLength N q t + 1)
        (wittRowCombination p N q d t (wittLength N q t + 1) i ch.2)
      (D p (PrimeCoordinates.PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ importedOrder N q d t})
    (fun i h => wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMaximalMinor4
        (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((VariableIndex2.y b j' : VariableIndex2 N q d
        (rankBound2 N t)), i)) j₁, signedMaximalMinor4 (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
        ((VariableIndex2.y b j' : VariableIndex2 N q d (rankBound2 N t)), i)) j₂] h))
    (δ₀ := d * (relationDegree N q d t + (degreeProduct N q d t : ℝ) + relationMultiplierWeightBound N q d t)) (b :=
        minorRelationWeightBound N (wittLength N q t) (degreeProduct N q d t))
    (fun ch hch => hStep17 ch hch) ⟨(0, 0), by simp [indexWeight]⟩
    (fun i hNLeMul3 hNN => by
      obtain ⟨hb, hBridgeAux, hbNeZero, hBridge, hbUpper, hSizeEq2⟩ :=
          hBridgeExists p (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2 N q d (rankBound2 N t) × Fin d) N
          (wittLength N q t)
        (degreeProduct N q d t) (fun b j => ((VariableIndex2.y b j : VariableIndex2 N q d (rankBound2 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt hNKappaNonneg hp) (P0 i) (γ i) (hP0Ne i) (hPolySpec i) (hds i) hNLeMul3
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hbNeZero, hBridgeAux, hBridge, hbUpper⟩, hSizeEq2⟩)
  choose δ hDegree9 hHeight13 using fun i => (hG i).2
  refine ⟨fun i => shearBinaryForm (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i), δ,
    fun i => ⟨shearBinaryForm_ne_zero _ (hG i).1, isHomogeneous_shearBinaryForm _ (hDegree9 i), hHeight13 i⟩, ?_⟩
  have key := witt_relation_weight_bound hN σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c h' hNondegeneracy hKUpper3
      h δ hDegree9 hHeight13 hAux
  refine mem_mul_weightAtMost_of_le2 _ key ?_
  have hn3 : ((d * (relationDegree N q d t + degreeProduct N q d t + relationMultiplierWeightBound N q d t) +
      d * minorRelationWeightBound N (wittLength N q t) (degreeProduct N q d t) +
      d * importedOrder N q d t : ℕ) : ℝ) ≤ halfRelationWeightBound N q d t u := by exact_mod_cast sampleDegrees
  have hnLarge2 : ((d * ((N + 1) * importedOrder N q d t) + d * (relationDegree N q d t + importedOrder N q d t) :
      ℕ) : ℝ) ≤ halfRelationWeightBound N q d t u := by
    exact_mod_cast hPeriod2
  push_cast at hn3 hnLarge2
  exact max_le (by linarith) (by linarith)

end ArithmeticCore.Roth2.Subspace2
