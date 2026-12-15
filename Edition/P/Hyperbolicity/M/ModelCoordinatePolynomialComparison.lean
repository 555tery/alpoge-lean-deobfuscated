/- Reading edition
Relates complex evaluation after coefficient extension to algebra evaluation and
constructs polynomial coordinate data for comparing two imported models.
-/

import P.Hyperbolicity.H.HyperbolicProofDependencyChain
import P.Hyperbolicity.H.HomogeneousCoordinatesForBirationalModels

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2.BirationalCoordinates

namespace ArithmeticCore.Hyperbolic2.Log2

namespace ModelCoordinateComparison

theorem eval_map_eq_aeval {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : ComplexVec N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_model_coordinate_polynomials [Algebra k ℂ] (Y₀ Y : ImportedModel k K) (S : Set (ComplexVec (Y.M + 1)))
    (hS : IsHomogeneousRelationLocus (k := k) Y.x S) :
    ∃ (dA degExtra : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + degExtra)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, hPowLe14, hA, _, hQTen, hRelation6⟩ := exists_homogeneous_fraction_representation (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.auxProof]; exact IntermediateField.mem_top)
  obtain ⟨degExtra, b, hBridge, hbt, hNonneg6⟩ :=
    exists_positive_degree_coordinate_map (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.auxProof]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x hPowLe14 * Y₀.x i :=
    funext fun i => by rw [hRelation6, mul_comm]
  have hAevalComp : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x hPowLe14 ^ m * aeval Y₀.x p := fun p m hp => by
    rw [aeval_aeval10, hAx, aeval_smul_of_isHomogeneous12 hp]
  refine ⟨dA, degExtra, fun i => X 0 * A i, b, X 0 ^ degExtra * aeval A (b 0), aeval Y.x hPowLe14, hQTen,
    fun i => (isHomogeneous_X _ _).mul (hA i), hBridge, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, hRelation6, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, hAevalComp _ _ (hBridge 0)]
    exact mul_ne_zero (pow_ne_zero _ hQTen) hNonneg6
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + degExtra)) :=
      ((isHomogeneous_X _ _).mul ((hBridge l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((hBridge 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, hAevalComp _ _ (hBridge l), hAevalComp _ _ (hBridge 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have hWitness : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [hWitness, aeval_smul_of_isHomogeneous12 (hBridge l), ← aeval_aeval10 y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ degExtra * h0

end ModelCoordinateComparison

open ModelCoordinateComparison in
theorem model_coordinate_comparison_step : LeftConclusionStep := by
  intro hLocal8 hLog hPairing2 exists_inner_data hSections k K _ _ _ _ Y n s d e g G hn hStepError hg hgx hG hGAtX hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g hStepError hg hgx
  obtain ⟨C, ω, ε, hCSpec8, hMin, hinner⟩ := hPairing2 k K Y Y' n s d g hStepError hg hY'
  obtain ⟨ξ, D, lambdaNNReal, ζ, hOpenInter, hSection⟩ := exists_inner_data k K Y Y' n s d _ _ g ω ε hStepError hMin
  have hcone : IsHomogeneousRelationLocus (k := k) Y'.x C.periodPoints2 := hCSpec8.1
  obtain ⟨dA, degExtra, a₀, b, h, q, hq, ha₀, hb, hax, hhx, auxiliaryBlockCompatibility⟩ :=
    exists_model_coordinate_polynomials Y Y' C.periodPoints2 hcone
  have hEvalZero : ∀ y ∈ C.periodPoints2, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have haxAux : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.openLocus, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.hasTangentGrowthBound x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have hyEq3 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [aeval_aeval10] at this
    refine hLocal8 (Y'.M + 1) n (Y.M + 1) (1 + degExtra) (1 + dA) C
      {y : ComplexVec (Y.M + 1) | ImportedLogarithmicSpecialAck.IsPointOf2 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨hZero, hContainsBounded2⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc hZero, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, aeval_smul_of_isHomogeneous12 hG', hContainsBounded2 G' e' hG' h0, mul_zero]
      · rw [hcz, aeval_smul_of_isHomogeneous12 (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have hAevalScale : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [eval_map_eq_aeval]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← aeval_aeval10]
        refine hEvalZero z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [aeval_aeval10, hAevalScale, aeval_smul_of_isHomogeneous12 hG', h0, mul_zero]
      · simp only [eval_mul, eval_map_eq_aeval]
        have h0 := hEvalZero z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [eval_map_eq_aeval]
      exact auxiliaryBlockCompatibility z hz l
    · rwa [eval_map_eq_aeval]
    · intro hmem
      apply hyEq3
      simpa only [eval_map_eq_aeval, Set.mem_ofPred_eq] using hmem
  have hNonzero : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, aeval_aeval10, haxAux, aeval_smul_of_isHomogeneous12 hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) hGAtX)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := hSections k K n Y' C ω ε ξ D lambdaNNReal ζ (h * aeval a₀ G) hn hCSpec8 hOpenInter hNonzero
    (fun y hy hy0 => hbound y hy hy0)
  exact hSection m j w hjm hw hW

end ArithmeticCore.Hyperbolic2.Log2
