/- Reading edition
Combines evaluation formulas for triangular entries and shape coordinates with denominator
factorization to recover the remaining stage coordinates as polynomial quotients.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2
open ArithmeticCore.V.Main7.SubstMap (subst)

namespace CoordinateQuotientBound
variable {s r : ℕ} {φ γ F : Type}

theorem eval_localPart [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    evaluationHom2 c (tailCoords z) (triangular j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold triangular
  split_ifs <;> simp [evaluationHom2, tailCoords]

theorem eval_unitCoord [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evaluationHom2 c (tailCoords z) (exists_uniform_multiplier_of_lifts a) = z.u a := by
  simp [exists_uniform_multiplier_of_lifts, evaluationHom2, tailCoords]

theorem eval_sizeCoord [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (hWitness : z.v false = 1) (a : Bool) :
    evaluationHom2 c (tailCoords z) (size a) = z.v a := by
  cases a <;> simp [size, evaluationHom2, tailCoords, hWitness]

theorem eval_shapeCoord [CommRing F] (c : γ → F) (P : Wiring s r φ) (z : SystemData2 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    evaluationHom2 c (tailCoords z) (kindOneTerm P j f i) = z.y j f (none, i) := by
  unfold kindOneTerm
  split_ifs with hk
  · simp [evaluationHom2, tailCoords]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_pow_indicator [Fintype φ] {R : Type} [CommMonoid R] (E : FactorIndex s r φ → R)
    (a : FactorIndex s r φ) : ∏ i, E i ^ of_single a 1 i = E a := by
  simp [of_single, pow_ite]

theorem prod_pow_shape_exponent [Fintype φ] {R : Type} [CommMonoid R] (P : Wiring s r φ)
    (E : FactorIndex s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ numeratorExponents P j f i = E (unitFactorIndex (P.shape f).real) * ∏ k, E (radialFactorIndex j f k) := by
  simp only [numeratorExponents, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_pow_indicator, Finset.prod_comm]
  simp only [prod_pow_indicator]

theorem shapeExponent_le [Fintype φ] (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ) (i : FactorIndex s r φ) :
    numeratorExponents P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : FactorIndex s r φ, of_single a 1 b ≤ 1 := fun a b => by
    unfold of_single; split_ifs <;> omega
  calc numeratorExponents P j f i
      = of_single (unitFactorIndex (P.shape f).real) 1 i + ∑ k, of_single (radialFactorIndex j f k) 1 i := by
        simp [numeratorExponents, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end CoordinateQuotientBound

open CoordinateQuotientBound in
theorem coordinate_quotient_bound : CoordinateQuotientBound := by
  intro hF hFApplied hBound hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z hMemAll hU hJac ev δ j f l i
  have hδ : δ ≠ 0 := hD hFApplied hBound s r D W T θ e t g φ P 𝓛 hS F c z hU hJac
  obtain ⟨hWitness, hAll⟩ := hMemAll
  obtain ⟨-, -, hj⟩ := hAll f
  obtain ⟨hjSpec, hjAux, hfr, -⟩ := hj j
  obtain ⟨-, hUNonzero, hUNondeg⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let bMatrix : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let yMatrix : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (hFApplied s r φ 𝓛.γ F P c (tailCoords z) z fun l k => by
    simp [tangentVariable, evaluationHom2, tailCoords]).1 j
  have hM : (scaledWiringMatrix P 𝓛 j f).map ev = yMatrix * bMatrix := by
    ext l k
    simp only [Matrix.map_apply, scaledWiringMatrix, map_mul, map_pow, eval_unitCoord, eval_sizeCoord c z hWitness,
      hframe, Matrix.mul_apply, Matrix.of_apply, yMatrix, bMatrix, ev]
    exact hfr l k
  have hB : (triangularMatrix 𝓛 j f).map ev = bMatrix := by
    ext i k
    simp only [Matrix.map_apply, triangularMatrix, Matrix.of_apply, ev, eval_localPart, bMatrix]
    split_ifs with hik
    · rfl
    · exact (hjAux (i, k) (lt_of_not_ge hik)).symm
  have hDetEqDiagProd : bMatrix.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => hjAux (i, k) hki
  have hadj := RingHom.map_adjugate ev (triangularMatrix 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (scaledWiringMatrix P 𝓛 j f * (triangularMatrix 𝓛 j f).adjugate).map ev = bMatrix.det • yMatrix := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (shapeNumeratorPoly P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [shapeNumeratorPoly, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      eval_shapeCoord c P z j f i (hjSpec · i), eval_localPart, le_refl, ite_true]
    simp only [Matrix.smul_apply, yMatrix, Matrix.of_apply, hDetEqDiagProd, smul_eq_mul]
    ring
  have hN : ∀ k, numeratorExponents P j f k ≤ weight13 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := shapeExponent_le P j f k
    unfold weight13
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (stageFactorPoly P 𝓛 k) ^ weight13 g = 1 := by
    have hDeltaEqProd : δ = ∏ k, ev (stageFactorPoly P 𝓛 k) ^ weight13 g := by
      simp only [δ, ev, exists_shift_large_norm_denominator, map_prod, map_pow]
    rw [← hDeltaEqProd]
    exact inv_mul_cancel₀ hδ
  have hFApplied2 := hF F _ (fun k => ev (stageFactorPoly P 𝓛 k)) (weight13 g) (numeratorExponents P j f) δ⁻¹
    (ev (shapeNumeratorPoly P 𝓛 j f l i)) hN hinv
  rw [prod_pow_shape_exponent, hnum] at hFApplied2
  have hdiag : ∀ k, ev (stageFactorPoly P 𝓛 (radialFactorIndex j f k)) = z.b j f (k, k) := fun k => by
    simp [stageFactorPoly, radialFactorIndex, ev, eval_localPart]
  have hunif : ev (stageFactorPoly P 𝓛 (unitFactorIndex (P.shape f).real)) = u := by
    simp [stageFactorPoly, unitFactorIndex, ev, eval_unitCoord, u, κ]
  simp only [hdiag, hunif] at hFApplied2
  have hDiagProdNe : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (hUNonzero _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (hUNondeg j).2 f k)
  show ev (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i)) / δ = _
  have hEvalEq : ev (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i)) =
      ev (shapeNumeratorPoly P 𝓛 j f l i) * ∏ k, ev (stageFactorPoly P 𝓛 k) ^ (weight13 g - numeratorExponents P j f k) := by
    simp [scaledPoly, ev]
  rw [div_eq_inv_mul, hEvalEq, hnum]
  apply mul_right_cancel₀ hDiagProdNe
  linear_combination hFApplied2

end ArithmeticCore.FixedDegree2
