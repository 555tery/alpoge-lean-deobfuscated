/- Reading edition
Combines auxiliary polynomial existence, derivative bounds, signed minors, lifted
relations and weighted evaluation reductions to construct a binary form certificate for
sufficiently large primes.
-/

import P.ExplicitBounds.F.FrobeniusLiftRelationMembership

section
noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WeightFiltration

private theorem weight_at_least_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω
    : ι → ℝ}
    {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtLeast p dep K ω x) (h : y ≤ x) : Q ∈ weightAtLeast p dep K ω y :=
  mem_weightedDegGeOne.2 fun a ha => h.trans (mem_weightedDegGeOne.1 hQ a ha)

private theorem auxiliary_filtration_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ vanishingOrderSubmodule p K m N x) (h : y ≤
        x) : Q ∈ vanishingOrderSubmodule p K m N y := by
  rw [vanishingOrderSubmodule, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem inverse_det_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i
        : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [inverseMappedMatrix, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (PrimeCoordinates.PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem frobenius_lift_aeval_binary {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    wittFrobeniusSubstitution p dep K (aeval f h) = aeval (fun j => wittFrobeniusSubstitution p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem homogeneous_lift_product_weight_bound {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN :
    2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex
        : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (hNondegeneracy : LiftedRelationsMembership)
    (hKappaLower : 1 ≤ importedKappa22 N q d t u) (h : Fin d → MvPolynomial (Fin 2)
        (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ importedKappa16 N q d t) {δ₁ : ℝ}
    (hFrobeniusProduct : ∏ i, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t * wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q
            t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p)
                (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁,
                    signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                    ((MultiIndexPresentationVariable.y b j' :
                    MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₂] (h i)) ∈
      (specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2
          j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h')
              (multiIndexExponentSequence N q d t u) 1 ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure
              p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
              (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 δ₁) :
    liftedEnergyGProduct2 p N q d t * liftedBinaryFormProduct p N q d t (fun i => shearSecondVariable (shiftCoeff2 :
        (PrimeCoordinates.PrimeFieldClosure p)) (h i)) ∈
      (specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2
          j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h')
              (multiIndexExponentSequence N q d t u) 1 ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure
              p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
              (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1
        (max (δ₁ + d * importedKappa16 N q d t) (0 + d * ((N + 1) * importedKappa16 N q d t) + d * (importedKappa12 N q d t +
            importedKappa16 N q d t))) := by
  classical
  have hIndexedBound := fun i => frobenius_lift_relation_mem hNondegeneracy σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i hKappaLower
  have hX1 : ∀ l, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
      p) (X l) ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
          p) 1 1 :=
              fun l => WeightFiltration.frobenius_lift_x_mem_weight_one3 (p := p) (K :=
                  (PrimeCoordinates.PrimeFieldClosure p)) (importedKappa10 N q t) l
  have hKappaNonneg : (0 : ℝ) ≤ importedKappa16 N q d t := Nat.cast_nonneg _
  have hSizeNonneg2 : (0 : ℝ) ≤ importedKappa12 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hDeltaUpper : ∀ i, (δ i : ℝ) ≤ importedKappa16 N q d t := fun i => by exact_mod_cast hle i
  have hEqProdLifts : liftedEnergyGProduct2 p N q d t = ∏ i, wittFrobeniusSubstitution p (fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
      1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.energy,
          i)) ^ importedKappa12 N q d t * wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) ×
          Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
              i)) ^ importedKappa16 N q d t := by
    simp only [liftedEnergyGProduct2, map_prod, map_mul, map_pow]
  have hEvalEq : liftedBinaryFormProduct p N q d t (fun i => shearSecondVariable (shiftCoeff2 :
      (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      ∏ i, aeval (fun j => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) ((![X (MultiIndexPresentationVariable.a, i),
              X (MultiIndexPresentationVariable.fifthSingleton, i)] : Fin 2 → MvPolynomial _
              (PrimeCoordinates.PrimeFieldClosure p)) j))
        (shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) := by
    simp only [liftedBinaryFormProduct, map_prod, frobenius_lift_aeval_binary]
  have eA : ∀ i, (fun j => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (PrimeCoordinates.PrimeFieldClosure p) ((![X (MultiIndexPresentationVariable.a, i),
          X (MultiIndexPresentationVariable.fifthSingleton, i)] : Fin 2 →
          MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure
          p)) j)) =
      ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.a, i)), wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at hEvalEq
  rw [hEqProdLifts, hEvalEq, ← Finset.prod_mul_distrib]
  have eT : ∀ i, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
      p) (X (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t * wittFrobeniusSubstitution p (fun _ :
          MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q
          t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g, i)) ^ importedKappa16 N q d t *
      aeval ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.a, i)), wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
              1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton,
                  i))] (shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i)) =
      (wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t * wittFrobeniusSubstitution p (fun _ :
              MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t
              + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g, i)) ^ (importedKappa16 N q d t - δ i)) *
      (wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
          i)) ^ δ i *
        aeval ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
            (MultiIndexPresentationVariable.a, i)), wittFrobeniusSubstitution p (fun _ :
                MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t +
                1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.fifthSingleton,
                    i))] (shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h
                    i))) := by
    intro i
    have e : wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.g, i)) ^ importedKappa16 N q d t =
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
                (MultiIndexPresentationVariable.g, i)) ^ (importedKappa16 N q d t - δ i) * wittFrobeniusSubstitution p
                    (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
                    importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
                        i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1 := fun
      i => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.g, i)) ^ δ i *
    aeval ![wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.a, i)), wittFrobeniusSubstitution p (fun _ :
            MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
            (PrimeCoordinates.PrimeFieldClosure
            p) (X (MultiIndexPresentationVariable.fifthSingleton, i))] (shearSecondVariable (shiftCoeff2 :
                (PrimeCoordinates.PrimeFieldClosure p)) (h i)) with hα
  set β : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1 := fun
      i => C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i *
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)),
                i)) j₁, signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                    ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)),
                    i)) j₂] (h i)) with hβ
  set coordPolys : Fin d → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1 :=
      fun i => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
          (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t *
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
            i)) ^ (importedKappa16 N q d t - δ i) with hP1
  have hAlphaWeight : ∀ i, α i ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t +
      1) (PrimeCoordinates.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * importedKappa16 N q d t) := by
    intro i
    have h1 := WeightFiltration.aeval_mem_weight_of_total_degree_le2 (p := p) (ω := 1) ![wittFrobeniusSubstitution p
        (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.a,
            i)), wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
                Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
                    (X (MultiIndexPresentationVariable.fifthSingleton, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h
          i))
      (is_homogeneous_shear_second_variable _ (hhom i)).totalDegree_le
    refine mem_weight_at_most_of_le4 (mul_mem_weightAtMost (frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ (δ i)) h1) ?_
    nlinarith [hDeltaUpper i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hBetaWeight : ∀ i, β i ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t +
      1) (PrimeCoordinates.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * importedKappa16 N q d t) := by
    intro i
    have h1 := WeightFiltration.aeval_mem_weight_of_total_degree_le2 (p := p) (ω := 1)
        (fun j => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) ×
        Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) ((![signedMinorPoly
            (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b
            j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁,
                signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (PrimeCoordinates.PrimeFieldClosure p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
            p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i))
                j₁) ∈ _
          exact frobenius_lift_minor_mem_weight (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p)) (importedKappa10 N q t) N _ j₁
        · show wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
            p) (signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i))
                j₂) ∈ _
          exact frobenius_lift_minor_mem_weight (p := p) (K := (PrimeCoordinates.PrimeFieldClosure p))
              (importedKappa10 N q t) N _ j₂) (h i) (hhom
              i).totalDegree_le
    rw [← frobenius_lift_aeval_binary] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_weight_at_most_of_le4 (mul_mem_weightAtMost (pow_mem_weight_le (constant_mem_weight_at_most le_rfl (M₀ :
        (PrimeCoordinates.PrimeFieldClosure p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ importedKappa16 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hDeltaUpper i) hN1 (Nat.cast_nonneg _) hKappaNonneg
    nlinarith
  have hdiff := prod_sub_prod_mem_submodule_mul_weight (relationSpace p (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
      (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) α β 0 (fun _ :
          Fin d => ((N : ℝ) +
          1) * (importedKappa16 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hKappaNonneg)
    (fun i _ => mem_submodule_mul_weight_of_le _ (relation_mem_mul_weightAtMost hN σ B matrixIndex M M₀
        shiftCoeff2 j₁ j₂ i (hIndexedBound i).1 (hIndexedBound i).2
        (h i) (hhom i))
      (by nlinarith [hDeltaUpper i]))
    (fun i _ => hAlphaWeight i) (fun i _ => hBetaWeight i)
  have hProdWeight : ∏ i, coordPolys i ∈ weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
      (importedKappa5 N t) × Fin d => importedKappa10 N q t +
      1) (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ _i : Fin d, ((importedKappa12 N q d t : ℝ) + importedKappa16 N q d t)) :=
    WeightFiltration.prod_mem_weight_at_most_sum4 _ _ _
        fun i _ => mem_weight_at_most_of_le4 (mul_mem_weightAtMost (frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ _)
      (frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ _)) (by
        have : ((importedKappa16 N q d t - δ i : ℕ) : ℝ) ≤ importedKappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have hSumConstFin : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumConstFin] at hProdWeight
  rw [hSumConstFin] at hdiff
  have e2 : (∏ i, coordPolys i) * ∏ i, α i = (∏ i, coordPolys i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p (fun _ :
          MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10
          N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
              i)) ^ (importedKappa16 N q d t - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
            (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t *
          wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval
                  ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                      ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                      (importedKappa5 N t)), i)) j₁,
                      signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                          ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d
                          (importedKappa5 N t)),
                              i)) j₂] (h i)) := by
    have : (∏ i, coordPolys i) * ∏ i, β i = (∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i *
        wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N
        q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (X (MultiIndexPresentationVariable.g, i)) ^ (importedKappa16 N q d t
            - δ i))) *
        ∏ i, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
            (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t * wittFrobeniusSubstitution p (fun _ :
                MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q
                t + 1) (PrimeCoordinates.PrimeFieldClosure p) (aeval ![signedMinorPoly
                    (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                    MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁,
                        signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
                        ((MultiIndexPresentationVariable.y b
                        j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mem_submodule_mul_of_le2 le_sup_right (weight_at_most_mono5 (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_submodule_mul_weight_left2 _ hProdWeight hdiff)
  · have hQ : ∏ i, (C (M₀ : (PrimeCoordinates.PrimeFieldClosure p)) ^ δ i * wittFrobeniusSubstitution p (fun _ :
      MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d
      => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.g,
          i)) ^ (importedKappa16 N q d t - δ i)) ∈
        weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ _i :
                Fin d, (importedKappa16 N q d t : ℝ)) :=
      WeightFiltration.prod_mem_weight_at_most_sum4 _ _ _
          fun i _ => mem_weight_at_most_of_le4 (mul_mem_weightAtMost (pow_mem_weight_le (constant_mem_weight_at_most le_rfl (M₀ :
          (PrimeCoordinates.PrimeFieldClosure p))) (δ i))
        (frobenius_lift_x_pow_mem_weight (importedKappa10 N q t) _ _)) (by
          have : ((importedKappa16 N q d t - δ i : ℕ) : ℝ) ≤ importedKappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [hSumConstFin] at hQ
    exact mem_submodule_mul_weight_of_le _ (mul_mem_submodule_mul_weight_left2 _ hQ hFrobeniusProduct) (le_max_left _ _)

theorem auxiliary_conclusion_of_weight_bounds : BinaryFormCertificateAssembly := by
  intro hAuxiliaryPolynomials chart hRefinement hBridgeExists hNondegeneracy hSize hDiv
  intro N q d t u hN hd p _ hp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hJ hj hM hMBound hMLower c h' hc hh'
  classical
  obtain ⟨n1, hScaledSumUpper, sampleDegrees, hSampleBound, hNKappaNonneg, hKLower, hKUpper⟩ :=
      kappa_bounds_le_degree_constant (N := N) (q := q) (d := d) (t := t) (u
      := u) hN hd
  have hSizeNonneg2 : (0 : ℝ) ≤ importedKappa12 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ importedKappa10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ importedKappa5 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ importedKappa5 N t := Nat.one_le_iff_ne_zero.2 (by unfold importedKappa5 importedKappa4; positivity)
  have hKappaProdLower : (4 * importedKappa10 N q t + 4) * (importedKappa10 N q t + 1) * (importedKappa5 N t +
      1) ≤ importedKappa12 N q d t := by
      unfold importedKappa12; omega
  have hTm : ((4 * importedKappa10 N q t + 4) * (importedKappa10 N q t + 1) * (importedKappa5 N t + 1) :
      ℝ) ≤ importedKappa12 N q d t := by
      exact_mod_cast hKappaProdLower
  have hKappaLinearLower : (4 * importedKappa10 N q t + 4 : ℝ) ≤ importedKappa12 N q d t := by
    have h1 : 4 * importedKappa10 N q t + 4 ≤ (4 * importedKappa10 N q t + 4) * ((importedKappa10 N q t + 1) *
        (importedKappa5 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hKappaProdLower
  have hKappaQuadLower : (importedKappa10 N q t + 1) * (importedKappa10 N q t + 2) ≤ importedKappa12 N q d t := by
    have h1 : importedKappa10 N q t + 2 ≤ (4 * importedKappa10 N q t + 4) * (importedKappa5 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (importedKappa10 N q t), Nat.zero_le (importedKappa10 N q t * importedKappa5 N t)]
    have h2 : (importedKappa10 N q t + 1) * (importedKappa10 N q t + 2) ≤ (4 * importedKappa10 N q t + 4) *
        (importedKappa10 N q t + 1) * (importedKappa5 N
        t + 1) :=
      calc _ ≤ (importedKappa10 N q t + 1) * ((4 * importedKappa10 N q t + 4) * (importedKappa5 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans hKappaProdLower
  have hb : 8 * (q + 1) * N ≤ 2 ^ importedKappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((importedKappa6 N q + 1) * N) ≤ 2 ^ importedKappa7 N q := by
    have e : 2 ^ importedKappa7 N q = 2 ^ importedKappa6 N q * 2 ^ N * 2 ^ ((importedKappa6 N q + 1) * N) := by
      rw [importedKappa7, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ hP0Ne hPExactWeight2 hGammaBound15 hRefinementAux hCoeffCondition using fun i : Fin d =>
    hAuxiliaryPolynomials p (PrimeCoordinates.PrimeFieldClosure p) N q (importedKappa5 N t) (importedKappa6 N q)
        (importedKappa7 N q) (importedKappa9 N q t) (importedKappa10 N q t) (importedKappa12 N q d
        t)
      (inverseMappedMatrix p N q d σ B i) (by omega) (lt_of_le_of_lt hKLower hp) hb hc' rfl hKappaQuadLower
  have hds : ∀ i, γ i ≤ importedKappa14 N q d t := by
    intro i
    have e : ((importedKappa14 N q d t : ℕ) : ℝ) = N * (importedKappa9 N q t + 3 + (importedKappa6 N q + 1 + 2 * importedKappa7 N
        q)) * importedKappa12 N q d t := by
      simp only [importedKappa14, importedKappa8]; push_cast; ring
    have := hGammaBound15 i
    rw [e]; linarith
  have hIndexWeightNonneg : ∀ I : WittMultiIndex fun _ : Fin N => importedKappa10 N q t + 1, 0 ≤ indexWeight p 1 I :=
    fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : WittMultiIndex fun _ : Fin N => importedKappa10 N q t + 1), indexWeight p 1 I ≤ 4 *
      (importedKappa10 N q t : ℝ) +
      3 → ∀ j,
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
          (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t)
          N (inverseMappedMatrix p N q d σ B i f))
          (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈ weightAtLeast p (fun _ : Fin N =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure
              p) (indicatorWeight2 {j}) (importedKappa9 N q t * importedKappa12 N q d t) := by
    intro i f I hI j
    exact weight_at_least_of_le (hRefinement p (PrimeCoordinates.PrimeFieldClosure p) N _ _ (P0 i) _ _
        (inverse_det_coeff_zero_ne_zero σ B i f (hMLower i f))
        (hRefinementAux i f) I hI j) (by linarith)
  have hIndexWeightBound : ∀ i f (I : WittMultiIndex fun _ : Fin N => importedKappa10 N q t + 1),
      indexWeight p 1 I ≤ 4 * (importedKappa10 N q t : ℝ) + 3
      →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ importedKappa5 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i
              f)) (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i))) ∈
        vanishingOrderSubmodule p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
            ((importedKappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - importedKappa8 N q) *
            importedKappa12 N q d t +
          (importedKappa10 N q t + 1) * (importedKappa5 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : indexWeight p 1 I ≤ ((4 * importedKappa10 N q t + 3 : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := chart p (PrimeCoordinates.PrimeFieldClosure p) N (importedKappa5 N t) (importedKappa10 N q t)
        (4 * importedKappa10 N q t + 3) (inverseMappedMatrix p N q
        d σ
        B i f) e (P0 i) _
      (inverse_det_coeff_zero_ne_zero σ B i f (hMLower i f)) hle (hCoeffCondition i f e he hle) I hI'
    refine auxiliary_filtration_of_le h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have hKappaCast : (importedKappa8 N q : ℝ) = importedKappa6 N q + 2 * importedKappa7 N q + 4 := by simp [importedKappa8]
    rw [show ((4 * importedKappa10 N q t + 3 : ℕ) : ℝ) = 4 * (importedKappa10 N q t : ℝ) + 3 by push_cast; ring, hKappaCast]
    nlinarith [mul_le_mul_of_nonneg_right hE hSizeNonneg2, hTm]
  have hIndexAux : ∀ i (I : WittMultiIndex fun _ : Fin N => importedKappa10 N q t + 1) (a : Fin (N - 1) → WittVector p
      (PrimeCoordinates.PrimeFieldClosure p)),
      indexWeight p 1 I ≤ 4 * (importedKappa10 N q t : ℝ) + 3 →
      (∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
          (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1, R' ∈ weightAtMost
          p _ _ 1 (evaluationWeightBound N q d t) ∧
        R' ∈ weightAtMost p _ _ (fun x => multiIndexVariableWeight N q d t c h' x.1) (multiIndexStageWeightBound N q d t u h' 0 / d) ∧
        energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0
                i)) - R' ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t)) ∧
      energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
            (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.squareInterp,
            i)) ^ importedKappa12 N q d
            t} ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t) ∧
      energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a (D p (PrimeCoordinates.PrimeFieldClosure p) I (P0 i)) ∈
        weightAtMost p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
            importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (importedKappa12 N q
                d t + (importedKappa14 N q d t : ℝ)) := by
    intro i I a hI
    have hWeightBound := diff_mem_weight_eq I (hPExactWeight2 i)
    have hγ' : γ i - indexWeight p 1 I ≤ importedKappa14 N q d t := by linarith [hds i, hIndexWeightNonneg I]
    exact ⟨hSize N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hMLower c h' hc hh' i a _ _ hWeightBound hγ'
        (fun f j => hframe i f I hI j),
      hDiv chart N q d t u hN hd p hp R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hMLower i a _ _ hWeightBound hγ'
        (fun f e he hle => hIndexWeightBound i f I hI e he hle),
      mem_weight_at_most_of_le4 (mem_weight_kappa_add_of_exact_weight i a hWeightBound) (by linarith [hIndexWeightNonneg I])⟩
  choose R' hR1 hRPrimeSpec hRPrimeBound3 using fun i I a hI => (hIndexAux i I a hI).1
  have hDMulUpper : (d : ℝ) * evaluationWeightBound N q d t ≤ importedKappa22 N q d t u := by exact_mod_cast n1
  have hDMulSumUpper : (d : ℝ) * (importedKappa12 N q d t + evaluationWeightBound N q d t) ≤
      importedKappa22 N q d t u := by exact_mod_cast hScaledSumUpper
  have hChoiceBound : ∀ ch : Fin d → (WittMultiIndex (fun _ : Fin N => importedKappa10 N q t + 1) × (Fin (N - 1) → WittVector p
      (PrimeCoordinates.PrimeFieldClosure p))),
      (∀ i, indexWeight p 1 (ch i).1 ≤ 4 * (importedKappa10 N q t : ℝ) + 3) →
      ∏ i, energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i (ch i).2 (D p
          (PrimeCoordinates.PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
            (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2
            j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h')
              (multiIndexExponentSequence N q d t u) 1 ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure
              p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p (fun _ : MultiIndexPresentationVariable N q d
              (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) 1 (d *
                  (importedKappa12 N q d t + (importedKappa14 N
                  q d t : ℝ) + evaluationWeightBound N q d t)) := by
    intro ch hch
    exact auxiliary_product_mem_relation_mul_weight hd σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c h'
        (Nat.cast_nonneg _) hDMulUpper hDMulSumUpper _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hRPrimeSpec _ _ _ _)
      (fun i => hRPrimeBound3 _ _ _ _) (fun i => (hIndexAux i _ _ (hch i)).2.1) (fun i => (hIndexAux i _ _ (hch
          i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((MultiIndexPresentationVariable.y x.1 x.2 :
          MultiIndexPresentationVariable N q d (importedKappa5 N
          t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [MultiIndexPresentationVariable.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hFrobeniusProduct⟩ := exists_forms_prod_mem_submodule_mul_weight (p := p) (dep :=
      (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
      importedKappa10 N q t + 1)) (K := (PrimeCoordinates.PrimeFieldClosure p)) (specializedNullSpace p N q d
          (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N
              q d t u) (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
              (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h')
                  (multiIndexExponentSequence N q d t u) 1 ⊔ relationSpace p (PrimeCoordinates.PrimeFieldClosure
                  p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
              (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)))
    (fun ch : WittMultiIndex (fun _ : Fin N => importedKappa10 N q t + 1) × (Fin (N - 1) →
        WittVector p (PrimeCoordinates.PrimeFieldClosure p))
        =>
      indexWeight p 1 ch.1 ≤ 4 * (importedKappa10 N q t : ℝ) + 3)
    (fun i => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.energy, i)) ^ importedKappa12 N q d t)
    (fun i ch => ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => importedKappa10 N q t + 1)
        (wittRowCombination p N q d t (importedKappa10 N q
        t + 1) i ch.2)
      (D p (PrimeCoordinates.PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ importedKappa16 N q d t})
    (fun i h => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (aeval ![signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' =>
            ((MultiIndexPresentationVariable.y b j' : MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₁,
            signedMinorPoly (PrimeCoordinates.PrimeFieldClosure p) (fun b j' => ((MultiIndexPresentationVariable.y b j' :
                MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) j₂] h))
    (δ₀ := d * (importedKappa12 N q d t + (importedKappa14 N q d t : ℝ) + evaluationWeightBound N q d t)) (b :=
        finalWeightBound N (importedKappa10 N q t)
        (importedKappa14 N q d t))
    (fun ch hch => hChoiceBound ch hch) ⟨(0, 0), by
      simp only [indexWeight, Finsupp.support_zero, Finset.sum_empty, Finsupp.sum_zero_index, map_zero]
      positivity⟩
    (fun i hChoice hNN => by
      obtain ⟨hb, hBridgeAux, hbNeZero, hBridge, hbUpper, hBridgeBound⟩ :=
          hBridgeExists p (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable N q d
          (importedKappa5 N t) ×
          Fin d) N (importedKappa10 N q t)
        (importedKappa14 N q d t) (fun b j => ((MultiIndexPresentationVariable.y b j :
            MultiIndexPresentationVariable N q d (importedKappa5 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt hNKappaNonneg hp) (P0 i) (γ i) (hP0Ne i) (hPExactWeight2 i) (hds i) hChoice
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨hbNeZero, hBridgeAux, hBridge, hbUpper⟩, hBridgeBound⟩)
  choose δ hDegree9 hHeight13 using fun i => (hG i).2
  refine ⟨fun i => shearSecondVariable (shiftCoeff2 : (PrimeCoordinates.PrimeFieldClosure p)) (h i), δ,
    fun i => ⟨shear_second_variable_ne_zero _ (hG i).1, is_homogeneous_shear_second_variable _ (hDegree9 i), hHeight13 i⟩, ?_⟩
  have key := homogeneous_lift_product_weight_bound hN σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c h' hNondegeneracy
      hKUpper h δ hDegree9 hHeight13 hFrobeniusProduct
  refine mem_submodule_mul_weight_of_le _ key ?_
  have hn3 : ((d * (importedKappa12 N q d t + importedKappa14 N q d t + evaluationWeightBound N q d t) + d *
      finalWeightBound N (importedKappa10 N q t)
      (importedKappa14 N
      q d t) +
      d * importedKappa16 N q d t : ℕ) : ℝ) ≤ halfKappa22 N q d t u := by exact_mod_cast sampleDegrees
  have hTotalDegreeBound : ((d * ((N + 1) * importedKappa16 N q d t) + d * (importedKappa12 N q d t + importedKappa16 N q d t) : ℕ) :
      ℝ) ≤ halfKappa22 N q d t u := by
    exact_mod_cast hSampleBound
  push_cast at hn3 hTotalDegreeBound
  exact max_le (by linarith) (by linarith)

end ArithBounds.SubspaceTheorem2
