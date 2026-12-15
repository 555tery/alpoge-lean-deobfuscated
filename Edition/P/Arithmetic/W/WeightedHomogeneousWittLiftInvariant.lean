/- Reading edition
Proves the first two Witt coefficient formulas and correction derivative identity for
weighted homogeneous polynomials by establishing the invariant on monomials and sums.
-/

import P.Arithmetic.W.WittCarryAndWeightedPolynomialLifts

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.MapsIntegerSteps
open MvPolynomial
open ArithmeticCore.D (wittConstCoeff twoCoordinateWittTriple renameToZerothCoordinates)

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {ω : Fin 3 → ℕ}

def HasWeightedWittExpansion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ω : Fin 3 → ℕ) (e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map wittConstCoeff f).IsWeightedHomogeneous ω e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous ω (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) f).coeff 0 = renameToZerothCoordinates K (MvPolynomial.map wittConstCoeff f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) f).coeff 1 =
      ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map wittConstCoeff f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map wittConstCoeff f)

omit [CharP K p] in
theorem wittLiftInvariant_zero (e : ℕ) : HasWeightedWittExpansion p K ω e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem has_weighted_witt_expansion_constant (c : WittVector p K) : HasWeightedWittExpansion p K ω 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, renameToZerothCoordinates, rename_C]
    rfl
  · simp [renameToZerothCoordinates, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

omit [CharP K p] in
theorem wittLiftInvariant_X (i : Fin 3) : HasWeightedWittExpansion p K ω (ω i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [twoCoordinateWittTriple, renameToZerothCoordinates]
  · fin_cases i <;> simp [twoCoordinateWittTriple, renameToZerothCoordinates, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

theorem HasWeightedWittExpansion.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : HasWeightedWittExpansion p K ω e g)
    (hh : HasWeightedWittExpansion p K ω e h) : HasWeightedWittExpansion p K ω e (g + h) := by
  obtain ⟨hg0, C1, hOneLe2, hg1, hg2, hg3⟩ := hg
  obtain ⟨hhBase, hTwoLeC, hhCoeff, hhFirst, hhSecond, hhThird⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add hhBase,
    C1 + hTwoLeC + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map wittConstCoeff g, MvPolynomial.map wittConstCoeff h]
      (D.wittCarryPoly p), ?_, ?_, ?_, ?_⟩
  · exact (hOneLe2.add hhCoeff).add (D.weighted_homogeneous_eval2 (D.isHomogeneous_frobSum p) hg0 hhBase)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hhFirst, map_add, map_add]
  · rw [eval₂_add, D.witt_add_coeff_one, hg1, hhFirst, hg2, hhSecond, map_add (MvPolynomial.map wittConstCoeff), ← D.embedZero_eval2Hom_fin2]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map wittConstCoeff), map_add, map_add, hg3, hhThird, D.pderiv_aeval_bivariate,
      D.pderiv_zero_witt_carry, D.pderiv_one_witt_correction]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_pow_char]
    ring

theorem HasWeightedWittExpansion.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : HasWeightedWittExpansion p K ω e₁ g)
    (hh : HasWeightedWittExpansion p K ω e₂ h) : HasWeightedWittExpansion p K ω (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hOneLe2, hg1, hg2, hg3⟩ := hg
  obtain ⟨hhBase, hTwoLeC, hhCoeff, hhFirst, hhSecond, hhThird⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul hhBase,
    MvPolynomial.map wittConstCoeff g ^ p * hTwoLeC + MvPolynomial.map wittConstCoeff h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have hGPowMul := (hg0.pow p).mul hhCoeff
    have hPowMul := (hhBase.pow p).mul hOneLe2
    have hSmulAdd : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have hSmulAddSwap : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [hSmulAdd] at hGPowMul
    rw [hSmulAddSwap] at hPowMul
    exact hGPowMul.add hPowMul
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hhFirst, map_mul, map_mul]
  · rw [eval₂_mul, D.witt_mul_coeff_one, hg1, hhFirst, hg2, hhSecond]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map wittConstCoeff)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hhThird, mul_zero, add_zero]
    rw [add_pow_char]
    have hPowSplit : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [hPowSplit]
    ring

theorem HasWeightedWittExpansion.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : HasWeightedWittExpansion p K ω e g) (n : ℕ) :
    HasWeightedWittExpansion p K ω (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using has_weighted_witt_expansion_constant (p := p) (K := K) (ω := ω) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem wittLiftInvariant_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    HasWeightedWittExpansion p K ω (Finsupp.weight ω m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight ω m = 0 + (m 0 * ω 0 + m 1 * ω 1 + m 2 * ω 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (has_weighted_witt_expansion_constant c).mul ((((wittLiftInvariant_X 0).pow _).mul ((wittLiftInvariant_X 1).pow _)).mul ((wittLiftInvariant_X 2).pow _))

theorem wittLiftInvariant_of_homogeneous {e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous ω e) : HasWeightedWittExpansion p K ω e f := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (HasWeightedWittExpansion p K ω e) (fun _ _ h1 h2 => h1.add h2) (wittLiftInvariant_zero e) ?_
  intro m hm
  have hm' := wittLiftInvariant_monomial (ω := ω) m (f.coeff m)
  rwa [hf (mem_support_iff.mp hm)] at hm'

end ArithmeticCore.EffectiveDiophantineBounds.MapsIntegerSteps
