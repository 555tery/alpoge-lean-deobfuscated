/- Reading edition
Shows that recombining a frame by an analytic invertible matrix family keeps it a frame
and preserves the boundary triple form trace and Gram determinant conditions on the unit
circle, assuming a certificate.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.P.PolynomialFrameWeightRestriction

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.FrameReductionOnCircle

open FrameWeightRestriction Matrix

variable {N n : ℕ}

private theorem asymptotic_cone_map_sum_smul {C : Cone N n} {y : ComplexVec N} {k : ℕ} {W : Fin k → ComplexVec N} (u : Fin k → ℂ)
    (hW : ∀ a, C.IsTangent2 y (W a)) : C.IsTangent2 y (∑ a, u a • W a) := by
  intro j
  rw [dotProduct_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hW a j, smul_zero]

private theorem dot_frameReduction_eq_mulVec (ξ : ComplexVec N) (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → ComplexVec N) (z : ℂ)
    (j : Fin n) : ξ ⬝ᵥ transformedFrame U B z j = (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) j := by
  simp only [transformedFrame, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rfl

private theorem re_star_dot_self_eq_normSq {k : ℕ} (v : ComplexVec k) : (star v ⬝ᵥ v).re = normSq2 v := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, normSq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem linearIndependent_cons_of_det_ne_zero {y : ComplexVec N} {B : Fin n → ComplexVec N} {U : Matrix (Fin n) (Fin n) ℂ}
    (hB : LinearIndependent ℂ (Fin.cons y B : Fin (n + 1) → ComplexVec N)) (hU : U.det ≠ 0) :
    LinearIndependent ℂ (Fin.cons y (fun j => ∑ a, U j a • B a) : Fin (n + 1) → ComplexVec N) := by
  rw [Fintype.linearIndependent_iff] at hB ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.smul_sum, smul_smul] at hg
  rw [Finset.sum_comm] at hg
  simp_rw [← Finset.sum_smul] at hg
  have h := hB (Fin.cons (g 0) fun a => ∑ j, g j.succ * U j a)
    (by rw [Fin.sum_univ_succ]; simpa only [Fin.cons_zero, Fin.cons_succ] using hg)
  have h0 : g 0 = 0 := by simpa using h 0
  have hWitness : (fun j => g j.succ) ᵥ* U = 0 := by
    ext a
    simpa [Matrix.vecMul, dotProduct] using h a.succ
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hU hWitness
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun hz j

theorem frameReduction_preserves_boundary_bounds (coneProps : ConeGeometry3) {C : MetricCone3 N n} {δ : ℝ} {φ : ComplexVec N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.isFrameCertificate δ φ e σ c) {T : ℝ} {X : ℂ → ComplexVec N}
    {B : ℂ → Fin n → ComplexVec N} {L : ℂ → Fin (n + 1) → ComplexVec N} {U : ℂ → Fin n → Fin n → ℂ}
    (hX : C.IsBoundedDualFrame T X B L) : (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) → AnalyticOnNhd ℂ U (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) →
      (∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z)).conjTranspose * Matrix.of (U z) = Matrix.of (restrictedWeightMatrix σ c L X z)) →
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (Fin.cons (X z) (transformedFrame U B z))) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (transformedFrame U B z j) ≤ n ∧
        Real.exp (-φ (X z)) ≤ blockMinGram (Fin.cons (X z) (transformedFrame U B z) : Fin (n + 1) → ComplexVec N) := by
  intro h1 _ hDetAux4 hHeightLe
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (Fin.cons (X z) (transformedFrame U B z)) := by
    intro z hz
    obtain ⟨⟨hInCone2, htan, hind⟩, _⟩ := hX.1 z hz
    refine ⟨hInCone2, fun a => ?_, linearIndependent_cons_of_det_ne_zero hind (hDetAux4 z hz)⟩
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using htan 0
    · simp only [Fin.cons_succ, transformedFrame]
      exact asymptotic_cone_map_sum_smul _ fun b => by simpa using htan b.succ
  refine ⟨hframe, fun z hz => ?_⟩
  have hzClosed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨⟨hInCone2, htan, hind⟩, hDual⟩ := hX.1 z hzClosed
  obtain ⟨hPeriodic6, -, -, hSmooth⟩ := hc.2 (X z) hInCone2 (h1 z hz)
  apply hSmooth _ (hframe z hzClosed)
  intro ξ hξ
  have hSpan := ((coneProps N n C.toCone).2.2 (X z) hInCone2).2.2.1 _ ⟨hInCone2, htan, hind⟩
  have hσ : ∀ i, (ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      (evalPairingMatrix σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a) i := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hSpan _ (hPeriodic6 i))
    have hgSpec : ∀ a, (L z a ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) = g a := by
      intro a
      rw [← hg, dotProduct_sum]
      simp only [dotProduct_smul, hDual, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [Matrix.mulVec, evalPairingMatrix, Matrix.of_apply, hgSpec]
    rw [← hg, dotProduct_sum, Fin.sum_univ_succ]
    simp only [dotProduct_smul, Fin.cons_zero, Fin.cons_succ, hξ, smul_eq_mul, mul_zero, zero_add]
    rfl
  have hw : (fun i => ξ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)) =
      evalPairingMatrix σ L X z *ᵥ fun a => ξ ⬝ᵥ B z a := funext hσ
  have hMatrixEq : (Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j)) =
      normalizedWeightMatrix c (X z) := by
    ext i j
    simp [normalizedWeightMatrix, h1 z hz]
  have hH : Matrix.of (restrictedWeightMatrix σ c L X z) =
      (evalPairingMatrix σ L X z).conjTranspose * normalizedWeightMatrix c (X z) * evalPairingMatrix σ L X z := by
    ext a b
    rfl
  have key : normSq2 (fun j => ξ ⬝ᵥ transformedFrame U B z j) = normSq2 (Matrix.of (U z) *ᵥ fun a => ξ ⬝ᵥ B z a) := by
    congr 1
    funext j
    exact dot_frameReduction_eq_mulVec ξ U B z j
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
      star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ (Mᴴ * M) *ᵥ v := by
    intro M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have e2 : ∀ (s : Matrix (Fin R) (Fin n) ℂ) (M : Matrix (Fin R) (Fin R) ℂ) (v : Fin n → ℂ),
      star (s *ᵥ v) ⬝ᵥ (M *ᵥ (s *ᵥ v)) = star v ⬝ᵥ (sᴴ * M * s) *ᵥ v := by
    intro s M v
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, hMatrixEq, key, realQuadraticForm, ← re_star_dot_self_eq_normSq, e1, e2, hHeightLe z hz, hH]


end ArithmeticCore.Hyperbolic2.FrameReductionOnCircle
