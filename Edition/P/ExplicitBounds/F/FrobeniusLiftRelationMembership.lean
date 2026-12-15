/- Reading edition
Checks that the explicit constant dominates the other degree constants and shows the
Frobenius lift of a key relation polynomial lies in the relation space, giving membership
in a weighted product.
-/

import P.ExplicitBounds.W.WittPolynomialWeightCalculus
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WeightFiltration

theorem kappa_bounds_le_degree_constant {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * evaluationWeightBound N q d t ≤ importedKappa22 N q d t u ∧
    d * (importedKappa12 N q d t + evaluationWeightBound N q d t) ≤ importedKappa22 N q d t u ∧
    d * (importedKappa12 N q d t + importedKappa14 N q d t + evaluationWeightBound N q d t) + d *
        finalWeightBound N (importedKappa10 N q t) (importedKappa14 N q d
        t) +
      d * importedKappa16 N q d t ≤ halfKappa22 N q d t u ∧
    d * ((N + 1) * importedKappa16 N q d t) + d * (importedKappa12 N q d t + importedKappa16 N q d t) ≤ halfKappa22 N q d t u ∧
    importedKappa16 N q d t ≤ importedKappa22 N q d t u ∧ importedKappa5 N t ≤ importedKappa22 N q d t u ∧
        1 ≤ importedKappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + importedKappa10 N q t + importedKappa5 N t + importedKappa11 N q d t +
      importedKappa12 N q d t +
      importedKappa13 N q d t + importedKappa15 N q t +
    importedKappa14 N q d t + importedKappa16 N q d t + importedKappa17 N q d t u + importedKappa18 N q d t u (d +
        1) + importedKappa19 N q d t u (d +
        1) +
    importedKappa21 N q d t + importedKappa20 N q t + 10 := ⟨_, rfl⟩
  have hk : importedKappa22 N q d t u = S ^ 8 := by rw [hS]; rfl
  have hHalfPowEightEq : halfKappa22 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hTenLeS : 10 ≤ S := by omega
  have hNLeS : N ≤ S := by omega
  have hDLeS : d ≤ S := by omega
  have hTS : importedKappa12 N q d t ≤ S := by omega
  have hKappaFourteenLeS : importedKappa14 N q d t ≤ S := by omega
  have hKappaSixteenLeS : importedKappa16 N q d t ≤ S := by omega
  have hKappaTenLeS : importedKappa10 N q t ≤ S := by omega
  have hrS : importedKappa5 N t ≤ S := by omega
  have hA1 : 1 ≤ importedKappa11 N q d t := by unfold importedKappa11; omega
  have hKappaProductBound : importedKappa12 N q d t * (importedKappa13 N q d t + 1) ≤ importedKappa17 N q d t u := by
    unfold importedKappa17
    have h1 : importedKappa12 N q d t * (importedKappa13 N q d t + 1) ≤
        2 * importedKappa12 N q d t * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 2 *
            importedKappa11 N q d t) + importedKappa12 N q d t +
          2 * importedKappa16 N q d t * N := by
      have hKappaThirteenLe : importedKappa13 N q d t ≤ 2 * importedKappa11 N q d t * importedKappa13 N q d t +
          2 * importedKappa11 N q d t := by
        have : importedKappa13 N q d t ≤ importedKappa11 N q d t * importedKappa13 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : importedKappa12 N q d t * (importedKappa13 N q d t + 1) ≤
          importedKappa12 N q d t * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 2 *
              importedKappa11 N q d t) + importedKappa12 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hKappaThirteenLe) _
      have hScaledKappaProductBound : importedKappa12 N q d t * (2 * importedKappa11 N q d t * importedKappa13 N q d t +
          2 * importedKappa11 N q d t) ≤
          2 * importedKappa12 N q d t * (2 * importedKappa11 N q d t * importedKappa13 N q d t + 2 * importedKappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : importedKappa12 N q d t * (importedKappa13 N q d t + 1) + importedKappa14 N q d t +
      importedKappa15 N q t + importedKappa20 N q t + 4 ≤ S
      := by omega
  have hLeSFourth : evaluationWeightBound N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hCubicProductBound : finalWeightBound N (importedKappa10 N q t) (importedKappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : homogeneousDegreeBound (importedKappa10 N q t) (importedKappa14 N q d t) = importedKappa16 N q d t := rfl
    unfold finalWeightBound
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
    calc d * evaluationWeightBound N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hDLeS hLeSFourth
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (importedKappa12 N q d t + evaluationWeightBound N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hDLeS (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfPowEightEq, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (importedKappa12 N q d t + importedKappa14 N q d t + evaluationWeightBound N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hDLeS (by omega)
    have h2 : d * finalWeightBound N (importedKappa10 N q t) (importedKappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul hDLeS hCubicProductBound
    have h3 : d * importedKappa16 N q d t ≤ S * S := Nat.mul_le_mul hDLeS hKappaSixteenLeS
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hTenMulFourthLeFifth, hTenMulCubeLeFourth, hTenMulSqLeCube,
          hThousandMulFifthLeEighth, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hHalfPowEightEq, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * importedKappa16 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hDLeS (Nat.mul_le_mul (by omega) hKappaSixteenLeS)
    have h2 : d * (importedKappa12 N q d t + importedKappa16 N q d t) ≤ S * (S + S) := Nat.mul_le_mul hDLeS (by omega)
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

omit [Fact p.Prime] in
private theorem frobenius_lift_C {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : wittFrobeniusSubstitution p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_minor_poly {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : MultiIndexPresentationVariable N q d (importedKappa5 N t) => (l, i)) (signedMaximalMinor3 (N :=
        N) (q := q) (d := d) (r₁
        := importedKappa5 N t) R j)) =
      signedMinorPoly K (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
          (importedKappa5 N t)), i)) j := by
  rw [signedMaximalMinor3, signedMinorPoly, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem frobenius_lift_relation_mem (hNondegeneracy2 : LiftedRelationsMembership) (σ : Fin d →
    (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ importedKappa22 N q d t u) :
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ :
            PrimeCoordinates.PrimeFieldClosure p) * signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
                t)), i)) j₁ -
            X (MultiIndexPresentationVariable.g, i) * X (MultiIndexPresentationVariable.a,
                i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1)
                (importedKappa22 N q d t u)
              (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) ∧
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀ :
            PrimeCoordinates.PrimeFieldClosure p) * (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
                t)), i)) j₂ +
            C (shiftCoeff2 : PrimeCoordinates.PrimeFieldClosure p) * signedMinorPoly
                (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d
                (importedKappa5 N t)), i)) j₁) - X (MultiIndexPresentationVariable.g,
                    i) * X (MultiIndexPresentationVariable.fifthSingleton,
                    i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10
                    N q t + 1) (importedKappa22 N q d t u)
              (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) := by
  have key := fun x => hNondegeneracy2 N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [specializedRelations, multiIndexRelations, map_rename_minor_poly]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [specializedRelations, multiIndexRelations, map_rename_minor_poly]

end WeightSection

section SlotSection
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem relation_mem_mul_weightAtMost (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀
        : (PrimeCoordinates.PrimeFieldClosure p)) * signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
            t)), i)) j₁ - X (MultiIndexPresentationVariable.g, i) * X (MultiIndexPresentationVariable.a,
                i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t +
                1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)))
    (hWeightBound16 : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (C (M₀
        : (PrimeCoordinates.PrimeFieldClosure p)) * (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5
            N t)), i)) j₂ + C (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) * signedMinorPoly
                (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y
                b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁) -
        X (MultiIndexPresentationVariable.g, i) * X (MultiIndexPresentationVariable.fifthSingleton,
            i)) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1)
            (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
            i)) ^ δ *
            aeval ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.a, i)), wittFrobeniusSubstitution p (fun _ :
                    MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                    1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton,
                        i))] (shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) h) -
      C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ * wittFrobeniusSubstitution p (fun _ :
          MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
          1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
              (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q
              d (importedKappa5 N t)), i)) j₁, signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                  ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t)), i)) j₂] h) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) *
              weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
              (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (δ *
                  ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, frobenius_lift_C] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, frobenius_lift_C, frobenius_lift_C] at hWeightBound16
  have hResidueEval : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval
      ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
          MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁, signedMinorPoly
          (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
              MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₂] h) =
      aeval ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly
          (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
              MultiIndexPresentationVariable N q d (importedKappa5 N t)),
              i)) j₁), wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                  1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                      (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q
                      d (importedKappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) ((![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
            t)), i)) j₁, signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) =
        ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)),
                i)) j₁), wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
                    (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                    1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                        (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N
                        q d (importedKappa5 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_shear_second_variable, hResidueEval, ← aeval_mul_of_is_homogeneous2 hh, ← aeval_mul_of_is_homogeneous2 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
      p) (X l) ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
          p) 1 1 :=
              fun l => WeightFiltration.frobenius_lift_x_mem_weight_one3 (p := p) (K :=
                  (PrimeCoordinates.PrimeFieldClosure p)) (importedKappa10 N q t) l
  refine mem_submodule_mul_weight_of_le _ (aeval_sub_aeval_mem_submodule_mul_weight2 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine mem_submodule_mul_weight_of_mem _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.a, i)) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
            1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                (importedKappa5 N t)), i)) j₁) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.a, i)) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t)), i)) j₁) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t
              + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t)), i)) j₁) - wittFrobeniusSubstitution p (fun _ :
                      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t
                      + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
                          i)) * wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
                          (importedKappa5 N t)
                          × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                              (X (MultiIndexPresentationVariable.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine mem_submodule_mul_weight_of_mem _ le_rfl ?_
      show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (MultiIndexPresentationVariable.a, i))) -
        C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
            1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                (importedKappa5 N t)), i)) j₂) ∈ _
      have e : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
              (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (MultiIndexPresentationVariable.a, i))) -
          C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t)), i)) j₂) =
          -(C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * (wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t
              + 1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                  (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                  (importedKappa5 N t)), i)) j₂) + C (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
                      wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
                      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                          (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                          (fun b j' => ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                              (importedKappa5 N t)), i)) j₁)) -
            wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                    (MultiIndexPresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
                        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                        1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton, i))) +
          (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) • (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N
                   t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                       (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                       ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁) -
            wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                    (MultiIndexPresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
                        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                        1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hWeightBound16) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.g, i)) * wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
            1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.a, i)) ∈ _
      exact mem_weight_at_most_of_le4 (mul_mem_weightAtMost (hX1 _) (hX1 _)) (by linarith)
    · show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.g, i)) * (wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton, i)) -
          algebraMap (PrimeCoordinates.PrimeFieldClosure p) _ (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) *
              wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5
              N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                  (X (MultiIndexPresentationVariable.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_weight_at_most_of_le4 (mul_mem_weightAtMost (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
        1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
            t)), i)) j₁) ∈ _
      exact mem_weight_at_most_of_le4 (mul_mem_weightAtMost (constant_mem_weight_at_most le_rfl _)
          (frobenius_lift_minor_mem_weight (importedKappa10 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) * wittFrobeniusSubstitution p (fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
        1) (PrimeCoordinates.PrimeFieldClosure p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N
            t)), i)) j₂) ∈ _
      exact mem_weight_at_most_of_le4 (mul_mem_weightAtMost (constant_mem_weight_at_most le_rfl _)
          (frobenius_lift_minor_mem_weight (importedKappa10 N q t) N _ j₂)) (by
          linarith)

end SlotSection

end ArithBounds.SubspaceTheorem2
