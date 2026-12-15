/- Reading edition
Factors the shape denominator into unit and diagonal contributions, bounds its exponents,
and derives the triangularity and scaled matrix identities for stage representatives.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V Indices2

namespace ShapeDenominatorClearing

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem prod_pow_indicator {α : Type} [CommMonoid α] (F : FactorIndex s r φ → α) (a : FactorIndex s r φ)
    (n : ℕ) : ∏ x, F x ^ of_single a n x = F a ^ n := by
  simp [of_single, pow_ite]

theorem prod_pow_shape_exponent {α : Type} [CommMonoid α] (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ)
    (F : FactorIndex s r φ → α) :
    ∏ x, F x ^ numeratorExponents P j f x = F (unitFactorIndex (P.shape f).real) * ∏ i, F (radialFactorIndex j f i) := by
  simp only [numeratorExponents, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, prod_pow_indicator]
  rw [Finset.prod_comm]
  simp only [prod_pow_indicator, pow_one]

omit [Fintype φ] in
theorem shapeExponent_le (P : Wiring s r φ) (j : Fin (s + 1)) (f : φ) (x : FactorIndex s r φ) :
    numeratorExponents P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : FactorIndex s r φ, of_single a 1 x ≤ 1 := fun a => by
    unfold of_single; split_ifs <;> simp
  simp only [numeratorExponents, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end ShapeDenominatorClearing

open ShapeDenominatorClearing in
theorem shape_denominator_clearing : ShapeDenominatorClearing := by
  intro hFractionRing hFApplied s r D W T θ e t g φ _ _ P 𝓛 hLevelSet R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * evaluationHom2 c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) = 0
    simp [scaledPoly, kindOneTerm, hk']
  · show evaluationHom2 c x (triangular j f q) = 0
    simp [triangular, not_le.mpr hq]
  set F : FactorIndex s r φ → R := fun i => evaluationHom2 c x (stageFactorPoly P 𝓛 i)
  have hE : E * ∏ i, F i ^ weight13 g = 1 := by
    rw [← hden, mul_comm]
    simp [exists_shift_large_norm_denominator, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := hLevelSet; omega
  have hk : ∀ i, numeratorExponents P j f i ≤ weight13 g := fun i =>
    (shapeExponent_le P j f i).trans (by unfold weight13; nlinarith)
  have hfr : ∀ (k : FactorIndex s r φ → ℕ) a,
      evaluationHom2 c x (scaledPoly P 𝓛 g k a) = evaluationHom2 c x a * ∏ i, F i ^ (weight13 g - k i) := by
    intro k a
    simp only [scaledPoly, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (triangularMatrix 𝓛 j f).map (evaluationHom2 c x)
  set M := (scaledWiringMatrix P 𝓛 j f).map (evaluationHom2 c x)
  have hDetAux4 : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show evaluationHom2 c x (triangular j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [triangular, hki']
  have hDenom : ∏ i, F i ^ numeratorExponents P j f i = evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * B.det := by
    rw [prod_pow_shape_exponent, hDetAux4]; rfl
  set w := E * ∏ i, F i ^ (weight13 g - numeratorExponents P j f i) with hw
  have hwu : w * (evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * B.det) = 1 := by
    have := hFractionRing R (FactorIndex s r φ) F (weight13 g) (numeratorExponents P j f) E 1 hk hE
    rwa [one_mul, hDenom] at this
  have hAddBound2 : (scaledWiringMatrix P 𝓛 j f * (triangularMatrix 𝓛 j f).adjugate).map (evaluationHom2 c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (evaluationHom2 c x) _
  have hcol : ∀ i, evaluationHom2 c x (shapeNumeratorPoly P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * evaluationHom2 c x (kindOneTerm P j f i) * B.det := by
    intro i
    rw [shapeNumeratorPoly, map_sub, map_mul, map_mul, map_intCast, map_prod, hDetAux4, ← hAddBound2]
    rfl
  have hY : ∀ i, E * evaluationHom2 c x (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i)) =
      w * evaluationHom2 c x (shapeNumeratorPoly P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have hMemRadical : ∀ i, E * evaluationHom2 c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)) =
      evaluationHom2 c x (kindOneTerm P j f i) := by
    intro i
    have := hFractionRing R (FactorIndex s r φ) F (weight13 g) 0 E (evaluationHom2 c x (kindOneTerm P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have hMatrixEntry : M l k = evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * evaluationHom2 c x (size (P.shape f).real) ^
      P.σ j k * P.eventual_base_mem (clearedRepresentatives P 𝓛 D W T e t g c x E) j l k := by
    show evaluationHom2 c x (scaledWiringMatrix P 𝓛 j f l k) = _
    simp only [scaledWiringMatrix, map_mul, map_pow]
    rw [(hFApplied s r φ 𝓛.γ R P c x (clearedRepresentatives P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * evaluationHom2 c x (size (P.shape f).real) ^ P.σ j k *
      P.eventual_base_mem (clearedRepresentatives P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) *
      (E * evaluationHom2 c x (scaledPoly P 𝓛 g (numeratorExponents P j f) (shapeNumeratorPoly P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * evaluationHom2 c x (scaledPoly P 𝓛 g 0 (kindOneTerm P j f i)))) * B i k
  simp only [hY, hMemRadical, hcol, ← hMatrixEntry]
  have key : ∀ i, (evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * evaluationHom2 c x (kindOneTerm P j f i) * B.det)) +
      ((P.shape f).e l : R) * evaluationHom2 c x (kindOneTerm P j f i)) * B i k =
      evaluationHom2 c x (exists_uniform_multiplier_of_lifts (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * evaluationHom2 c x (kindOneTerm P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end ArithmeticCore.FixedDegree2
