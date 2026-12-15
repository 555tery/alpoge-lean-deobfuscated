/- Reading edition
Computes evaluations of generic, unit, size, local and shape coordinate polynomials,
counts indicator and shape exponents in products, and bounds cleared-denominator quotients
to derive coordinate quotient bounds.
-/

import P.Arithmetic.C.ClearedStageSectionPolynomials
import P.Arithmetic.S.SectionInputAndClearedNumeratorBounds
import P.Arithmetic.S.StagePolynomialBoundsAndEvaluation
import P.Arithmetic.S.StagePolynomialBoundednessDuplicate
import P.Arithmetic.S.StageUnitAndCoordinateCancellation
import P.Arithmetic.S.StageDenominatorEvaluationIdentities

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections

namespace ClearedEvaluationBound

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem eval_genericCoord (c : γ → F) (z : SystemData2 s r φ F) (l : Fin s ⊕ Fin r) :
    evalParamsVars c (tailCoords z) (coord2 (γ := γ) (φ := φ) l) = z.x l := by
  simp [coord2, evalParamsVars, tailCoords]

theorem eval_unitCoord (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evalParamsVars c (tailCoords z) (exists_uniform_multiplier_of_lifts (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [exists_uniform_multiplier_of_lifts, evalParamsVars, tailCoords]

theorem eval_sizeCoord (c : γ → F) (z : SystemData2 s r φ F) (hWitness : z.v false = 1) (a : Bool) :
    evalParamsVars c (tailCoords z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, evalParamsVars, tailCoords, hWitness]

theorem eval_localPart (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    evalParamsVars c (tailCoords z) (triangular (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [triangular, evalParamsVars, tailCoords, h]
  · simp [triangular, h, hb q (lt_of_not_ge h)]

theorem eval_shapeCoord (c : γ → F) (z : SystemData2 s r φ F) (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    evalParamsVars c (tailCoords z) (kindOneTerm (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [kindOneTerm, evalParamsVars, tailCoords, h]
  · simp [kindOneTerm, h, hy h i]

theorem prod_pow_indicator [Fintype φ] [DecidableEq φ] (U : FactorIndex s r φ → F) (i : FactorIndex s r φ)
    (n : ℕ) :
    ∏ i', U i' ^ of_single i n i' = U i ^ n := by
  simp [of_single, pow_ite]

theorem indicatorExponent_le [DecidableEq φ] (i i' : FactorIndex s r φ) (n : ℕ) : of_single i n i' ≤ n := by
  unfold of_single; split <;> omega

theorem eval_cleared_div_eq [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : SectionInputIndex s r φ → F) (k : FactorIndex s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ denominatorExponent4 g) (hδ : evalParamsVars c x (boundaryFactor P 𝓛 g) ≠ 0) :
    evalParamsVars c x (scaledPoly P 𝓛 g k a) / evalParamsVars c x (boundaryFactor P 𝓛 g) =
      evalParamsVars c x a / ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ k i := by
  have hsplit : evalParamsVars c x (boundaryFactor P 𝓛 g) =
      (∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ (denominatorExponent4 g - k i)) *
        ∏ i, evalParamsVars c x (stageFactorPoly P 𝓛 i) ^ k i := by
    rw [boundaryFactor, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [scaledPoly, map_mul, map_prod, mul_comm (evalParamsVars c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem eval_cleared_zero_div_eq [Fintype φ] (P : Wiring s r φ) (𝓛 : RationalPolynomialData (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : SectionInputIndex s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : evalParamsVars c x (boundaryFactor P 𝓛 g) ≠ 0) :
    evalParamsVars c x (scaledPoly P 𝓛 g 0 a) / evalParamsVars c x (boundaryFactor P 𝓛 g) = evalParamsVars c x a := by
  rw [eval_cleared_div_eq P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_natAbs_exponents_le (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.IsAdmissible12 W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem kappaWeight_le (κ : RectangleRepresentation (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.IsAdmissible12 W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.sideLength2 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_natAbs_exponents_le κ W g hκ hW hsr
  unfold RectangleRepresentation.sideLength2
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end ClearedEvaluationBound

open ClearedEvaluationBound in
theorem cleared_evaluation_bound : ClearedEvaluationBound := by
  intro _ hGroundFamily hInvSize hIndep s r D W T θ e t g φ _ _ P 𝓛 hLevelSet F _ c z hConstantCase2 hU hJac
  have hδ := hIndep hGroundFamily hInvSize s r D W T θ e t g φ P 𝓛 hLevelSet F c z hU hJac
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, hPointwise, hShapeCond, -⟩, -, hsum⟩ := hLevelSet
  obtain ⟨hWitness, hAdmissible3⟩ := hConstantCase2
  obtain ⟨hloc, hLocCond, hj⟩ := hAdmissible3 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((hPointwise f).1 l).trans (by omega)
  have hPolyBound : 3 * (g * g) + 3 * g + 1 ≤ denominatorExponent4 g := by unfold denominatorExponent4; nlinarith
  have hfr := fun k a hk => eval_cleared_div_eq P 𝓛 g c (tailCoords z) k a hk hδ
  have hRankZero := fun a => eval_cleared_zero_div_eq P 𝓛 g c (tailCoords z) a hδ
  have hEvalU4 : ∀ a, evalParamsVars c (tailCoords z) (stageFactorPoly P 𝓛 (unitFactorIndex a)) = z.u a :=
      fun a => eval_unitCoord c z a
  have hEvalX3 : ∀ l, evalParamsVars c (tailCoords z) (stageFactorPoly P 𝓛 (coordFactorIndex l)) = z.x l :=
      fun l => eval_genericCoord c z l
  have hEvalV : evalParamsVars c (tailCoords z) (stageFactorPoly P 𝓛 sizeFactorIndex) = z.v true := eval_sizeCoord c z hWitness true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g 0 (exists_uniform_multiplier_of_lifts (P.shape f).real)) / evalParamsVars c (tailCoords z)
          (boundaryFactor P 𝓛 g) = z.u (P.shape f).real
      rw [hRankZero, eval_unitCoord]
    | some l =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g
          (of_single (unitFactorIndex (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (shiftedCoordPoly P 𝓛 f l)) / evalParamsVars c (tailCoords z) (boundaryFactor P 𝓛 g) = z.u' f l
      have hk : ∀ i : FactorIndex s r φ, of_single (unitFactorIndex (φ := φ) (P.shape f).real)
          ((P.shape f).e l).toNat i ≤ denominatorExponent4 g :=
        fun i => (indicatorExponent_le _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_pow_indicator, hEvalU4, shiftedCoordPoly, map_mul, map_pow, eval_genericCoord, eval_unitCoord,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g
        (of_single (coordFactorIndex (φ := φ) l) 1 + of_single (unitFactorIndex (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (inverseUnitPoly P 𝓛 f l)) / evalParamsVars c (tailCoords z)
          (boundaryFactor P 𝓛 g) = z.t f l
    have hk : ∀ i : FactorIndex s r φ, ((of_single (coordFactorIndex l) 1 + of_single (unitFactorIndex (P.shape f).real)
        (-(P.shape f).e l).toNat : FactorIndex s r φ → ℕ)) i ≤ denominatorExponent4 g := fun i => by
      have h1 := indicatorExponent_le (coordFactorIndex l) i 1
      have h2 := indicatorExponent_le (unitFactorIndex (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator, hEvalU4, hEvalX3,
      inverseUnitPoly, map_mul, map_pow, eval_unitCoord, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat *
        (hloc l).2
  · show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) / evalParamsVars c (tailCoords z)
        (boundaryFactor P 𝓛 g) = z.y j f (none, i)
    rw [hRankZero, eval_shapeCoord c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g 0 (size (P.shape f).real)) / evalParamsVars c (tailCoords z)
          (boundaryFactor P 𝓛 g) = z.v (P.shape f).real
      rw [hRankZero, eval_sizeCoord c z hWitness]
    | some q =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g 0 (triangular j f q)) / evalParamsVars c (tailCoords z)
          (boundaryFactor P 𝓛 g) = z.b j f q
      rw [hRankZero, eval_localPart c z j f (hj j).2.1]
  · cases o with
    | none =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g 0 (leadingCoordPowerPoly P 𝓛 e t f)) / evalParamsVars c (tailCoords z)
          (boundaryFactor P 𝓛 g) = z.β none f
      rw [hRankZero, leadingCoordPowerPoly, map_pow, eval_genericCoord, hLocCond]
    | some j' =>
      show evalParamsVars c (tailCoords z) (scaledPoly P 𝓛 g (stageExponents P D W j' f) (stageProductPoly P 𝓛 D T j' f)) /
          evalParamsVars c (tailCoords z) (boundaryFactor P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, hjLast⟩ := hj j'
      have hShapeBound := kappaWeight_le (P.shape f) D W g (hPointwise f) (by omega) (by omega) (by omega)
      have hG := (hShapeCond j').1
      have hk : ∀ i, stageExponents P D W j' f i ≤ denominatorExponent4 g := fun i => by
        have h1 := indicatorExponent_le (unitFactorIndex (φ := φ) (P.shape f).real) i ((P.shape f).sideLength2 D W)
        have h2 : (if (P.shape f).real then of_single sizeFactorIndex (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact indicatorExponent_le _ _ _
          · exact Nat.zero_le _
        simp only [stageExponents, Pi.add_apply]
        omega
      have hProdEval : ∏ i, evalParamsVars c (tailCoords z) (stageFactorPoly P 𝓛 i) ^ stageExponents P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).sideLength2 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold stageExponents
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_pow_indicator, hEvalU4, hWitness,
              one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_indicator,
              hEvalU4,
            hEvalV]
      have hnum : evalParamsVars c (tailCoords z) (stageProductPoly P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [stageProductPoly, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [eval_genericCoord, eval_localPart c z j' f hb']
      rw [hfr _ _ hk, hProdEval, hnum, ← hjLast, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ClearedStageSections
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

namespace CoordinateQuotientBound
variable {s r : ℕ} {φ γ F : Type}

theorem eval_localPart [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    evalParamsVars c (tailCoords z) (triangular j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold triangular
  split_ifs <;> simp [evalParamsVars, tailCoords]

theorem eval_unitCoord [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (a : Bool) :
    evalParamsVars c (tailCoords z) (exists_uniform_multiplier_of_lifts a) = z.u a := by
  simp [exists_uniform_multiplier_of_lifts, evalParamsVars, tailCoords]

theorem eval_sizeCoord [CommRing F] (c : γ → F) (z : SystemData2 s r φ F) (hWitness : z.v false = 1) (a : Bool) :
    evalParamsVars c (tailCoords z) (size a) = z.v a := by
  cases a <;> simp [size, evalParamsVars, tailCoords, hWitness]

theorem eval_shapeCoord [CommRing F] (c : γ → F) (P : Wiring s r φ) (z : SystemData2 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    evalParamsVars c (tailCoords z) (kindOneTerm P j f i) = z.y j f (none, i) := by
  unfold kindOneTerm
  split_ifs with hk
  · simp [evalParamsVars, tailCoords]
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
  intro hF hFApplied hBound hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z hConstantCase2 hU hJac ev δ j f l i
  have hδ : δ ≠ 0 := hD hFApplied hBound s r D W T θ e t g φ P 𝓛 hS F c z hU hJac
  obtain ⟨hWitness, hAdmissible3⟩ := hConstantCase2
  obtain ⟨-, -, hj⟩ := hAdmissible3 f
  obtain ⟨hjSpec, hjAux, hfr, -⟩ := hj j
  obtain ⟨-, hUNonzero, hUNondeg⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let bMatrix : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let yMatrix : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (hFApplied s r φ 𝓛.γ F P c (tailCoords z) z fun l k => by
    simp [tangentVariable, evalParamsVars, tailCoords]).1 j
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
  have hN : ∀ k, numeratorExponents P j f k ≤ denominatorExponent4 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := shapeExponent_le P j f k
    unfold denominatorExponent4
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (stageFactorPoly P 𝓛 k) ^ denominatorExponent4 g = 1 := by
    have hDeltaEqProd : δ = ∏ k, ev (stageFactorPoly P 𝓛 k) ^ denominatorExponent4 g := by
      simp only [δ, ev, boundaryFactor, map_prod, map_pow]
    rw [← hDeltaEqProd]
    exact inv_mul_cancel₀ hδ
  have hFApplied2 := hF F _ (fun k => ev (stageFactorPoly P 𝓛 k)) (denominatorExponent4 g) (numeratorExponents P j f) δ⁻¹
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
      ev (shapeNumeratorPoly P 𝓛 j f l i) * ∏ k, ev
          (stageFactorPoly P 𝓛 k) ^ (denominatorExponent4 g - numeratorExponents P j f k) := by
    simp [scaledPoly, ev]
  rw [div_eq_inv_mul, hEvalEq, hnum]
  apply mul_right_cancel₀ hDiagProdNe
  linear_combination hFApplied2

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2

theorem assembled_main_bound : ParametrizationFromPolynomialBounds :=
  assemble_polynomial_parametrization section_input_card_bound bounded_mul_prod_sub_powers stage_factor_polynomial_bound cleared_numerator_bound
      shape_monomial_bound scaled_adjugate_product_bound stage_coordinate_product_bound stage_polynomial_bounded section_polynomial_bounds cancel_complementary_power_product
          stage_factor_and_det_evaluation dependent_jacobian_specialization difference_chart_equation_evaluation stage_rescaling_identities shape_denominator_clearing
              stage_denominator_cancellation stage_factor_bounds_transfer stage_coordinate_bound_transfer stage_input_reconstruction section_input_of_coordinate_bound
                  eval_stage_denominator_ne_zero cleared_evaluation_bound coordinate_quotient_bound

end ArithmeticCore.FixedDegree2
