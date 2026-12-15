/- Reading edition
Proves shear identities and squarefreeness preservation, derives separability after
dehomogenization, and combines coefficient and resultant estimates to bound a Bézout
constant.
-/

import P.Arithmetic.S.SquarefreeFormHeightAndShearStatements
import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.L.LogHouseClosurePropertiesDuplicate

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial

namespace ShearIdentities

variable {R : Type} [CommRing R]

lemma shear_X_zero (j : R) : shearMatrix j (X 0) = X 0 - C j * X 1 := by
  simp [shearMatrix]

lemma shear_X_one2 (j : R) : shearMatrix j (X 1) = X 1 := by
  simp [shearMatrix]

lemma shear_C (j a : R) : shearMatrix j (C a) = C a := by
  simp [shearMatrix, algebraMap_eq]

lemma shear_add (j : R) (p q : MvPolynomial (Fin 2) R) : shearMatrix j (p + q) =
    shearMatrix j p + shearMatrix j q := by
  simp [shearMatrix]

lemma shear_mul (j : R) (p q : MvPolynomial (Fin 2) R) : shearMatrix j (p * q) =
    shearMatrix j p * shearMatrix j q := by
  simp [shearMatrix]

lemma eval_aeval_eq_eval_comp5 (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma eval_shear_add_mul (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    evalBinaryForm (shearMatrix j G) (x + j * y) y = evalBinaryForm G x y := by
  unfold evalBinaryForm shearMatrix
  rw [eval_aeval_eq_eval_comp5]
  congr 2
  funext i
  fin_cases i <;> simp

lemma eval_shear_zero_one (j : R) (G : MvPolynomial (Fin 2) R) :
    evalBinaryForm (shearMatrix j G) 0 1 = evalBinaryForm G (-j) 1 := by
  have h := eval_shear_add_mul j G (-j) 1
  simpa using h

lemma shear_is_homogeneous (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (shearMatrix j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1)
      (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold shearMatrix
  exact h

lemma map_shear {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (shearMatrix j G) = shearMatrix (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, map_mul, hp, map_mul, shear_mul, map_X]
    fin_cases n <;> simp [shear_X_zero, shear_X_one2]

lemma shear_neg_shear_X_zero (j : R) : shearMatrix (-j) (shearMatrix j (X 0)) = X 0 := by
  rw [shear_X_zero]
  simp [shearMatrix, algebraMap_eq]

lemma shear_neg_shear (j : R) (G : MvPolynomial (Fin 2) R) : shearMatrix (-j) (shearMatrix j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, shear_mul, hp]
    fin_cases n
    · show p * shearMatrix (-j) (shearMatrix j (X 0)) = p * X 0
      rw [shear_neg_shear_X_zero]
    · simp [shear_X_one2]

end ShearIdentities

open ShearIdentities in
theorem shear_identities : ArithmeticCore.SquarefreeHomogeneousForm.ShearIdentities := by
  intro R _ j G
  exact ⟨shear_is_homogeneous j G, eval_shear_add_mul j G, eval_shear_zero_one j G,
    fun S _ f => map_shear f j G, shear_neg_shear j G⟩

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

def BinaryFormBezoutHeightBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → evalBinaryForm G 0 1 ≠ 0 →
      0 ≤ B' →
    (∀ i, logHouse (G.coeff i) ≤ B') →
    ∃ (Target2 : 𝓞 F) (u w : Polynomial (𝓞 F)), Target2 ≠ 0 ∧
      u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C Target2 ∧
      logHouse Target2 ≤ 8 * q ^ 2 * (B' + 1)

def BinaryBezoutFromUnivariateBounds : Prop := DehomogenizationIdentities → DehomogenizedDegreeAndSeparability → SeparableBezoutHeightBound → BinaryFormBezoutHeightBound

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace ShearAlgebra

theorem eval_zero_one_eq_top_coeff {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : evalBinaryForm G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [evalBinaryForm, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hNonzero
    have hIndexWeightEq : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hNonzero
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

end ShearAlgebra

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial

namespace SquarefreeShearFromIdentities

theorem shear_mul {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    shearMatrix j (a * b) = shearMatrix j a * shearMatrix j b := by
  unfold shearMatrix
  exact map_mul _ a b

theorem shear_dvd_of_dvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    shearMatrix j a ∣ shearMatrix j b := by
  unfold shearMatrix
  exact map_dvd _ h

theorem is_unit_shear {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (shearMatrix j a) := by
  unfold shearMatrix
  exact h.map _

end SquarefreeShearFromIdentities

open SquarefreeShearFromIdentities in
theorem squarefree_shear_of_identities : SquarefreeShearFromIdentities := by
  intro hA K _ j G hG x hx
  have hinv : shearMatrix j (shearMatrix (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hShearInv : shearMatrix (-j) (shearMatrix j G) = G := (hA K j G).2.2.2.2
  have hd : shearMatrix (-j) x * shearMatrix (-j) x ∣ G := by
    rw [← shear_mul, ← hShearInv]
    exact shear_dvd_of_dvd (-j) hx
  rw [← hinv]
  exact is_unit_shear j (hG _ hd)

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial

namespace DehomogenizationIdentities

theorem dehomogenize_at_first_one_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    dehomogenizeAtFirstOne G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [dehomogenizeAtFirstOne, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem dehomogenize_first_coeff_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (dehomogenizeAtFirstOne G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [dehomogenize_at_first_one_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem binary_exponents_eq_sum_single {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem dehomogenize_first_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) :
    dehomogenizeAtFirstOne (map f G) = (dehomogenizeAtFirstOne G).map f := by
  rw [dehomogenizeAtFirstOne, dehomogenizeAtFirstOne, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
      hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end DehomogenizationIdentities

open DehomogenizationIdentities in
theorem dehomogenize_coeff_and_map : DehomogenizationIdentities := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => dehomogenize_first_map f G⟩
  have hIndexWeightEq : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [dehomogenize_first_coeff_eq_sum]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [binary_exponents_eq_sum_single m (hIndexWeightEq m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := hIndexWeightEq m hm
    simp [show m 1 ≠ i by omega]

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial

private lemma eval_swapped_eq_dehomogenize {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = dehomogenizeAtFirstOne G := by
  rw [dehomogenizeAtFirstOne, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma rename_swap_swap {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hSwapInvol : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hSwapInvol, rename_id_apply]

private lemma homogenize_dehomogenize_eq_swap {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (dehomogenizeAtFirstOne G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (eval_swapped_eq_dehomogenize G)

private lemma eval_homogenize_one_zero {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ hPair hNonzero
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem dehomogenize_degree_and_separable : DehomogenizedDegreeAndSeparability := by
  intro K _ _ q G hG hsq hPairZeroOne
  have hH := homogenize_dehomogenize_eq_swap hG
  have hc : (dehomogenizeAtFirstOne G).coeff q ≠ 0 := by
    rw [← eval_homogenize_one_zero, hH]
    rw [evalBinaryForm, ← rename_swap_swap G, eval_rename] at hPairZeroOne
    convert hPairZeroOne using 3
    funext i
    fin_cases i <;> simp
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    simp [evalBinaryForm] at hPairZeroOne
  have hle : (dehomogenizeAtFirstOne G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hGNeZero).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [dehomogenizeAtFirstOne] using h
  have hIndexWeightEq : (dehomogenizeAtFirstOne G).natDegree = q :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hIndexWeightEq, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have hNeZero : dehomogenizeAtFirstOne G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hIndexWeightEq, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0,
        Polynomial.natDegree_mul hp0 hp0]
  have hGEq : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      rename_swap_swap]
  have hunit := (hsq _ ⟨_, hGEq⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [rename_swap_swap] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map
      (aeval ![Polynomial.X, (1 : Polynomial K)])

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open MvPolynomial NumberField ArithmeticCore.HeightElimination ArithmeticCore.F

namespace BinaryBezoutFromUnivariateBounds

theorem eval_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : evalBinaryForm (map f G) 0 1 = f (evalBinaryForm G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [evalBinaryForm, evalBinaryForm, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem log_house_zero2 {F : Type} [Field F] [NumberField F] : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, house]

end BinaryBezoutFromUnivariateBounds

open BinaryBezoutFromUnivariateBounds in
theorem binary_bezout_from_univariate_bounds : BinaryBezoutFromUnivariateBounds := by
  intro hAC hAEstimate hConstBound F _ _ q G B' hq hG hsq hPairZeroOne hB' hCoeffBound
  obtain ⟨hFirstAC, hSecondAC⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hMapEvalNeZero : evalBinaryForm (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [eval_map_zero_one]
    exact fun h => hPairZeroOne (hinj (h.trans (map_zero _).symm))
  obtain ⟨hIndexWeightEq, hsep⟩ := hAEstimate F q _ (hG.map _) hsq hMapEvalNeZero
  rw [hSecondAC] at hIndexWeightEq hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hIndexWeightEq
  refine hConstBound F q (dehomogenizeAtFirstOne G) B' hq hIndexWeightEq hsep hB' fun i => ?_
  rw [hFirstAC i]
  split_ifs
  · exact hCoeffBound _
  · rw [log_house_zero2]; exact hB'

end ArithmeticCore.SquarefreeHomogeneousForm

end

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.F

namespace ProjectiveHeightFromQuotientFormula

variable {F : Type} [Field F] [NumberField F]

theorem sum_weighted_log_place_eq_log_norm (y : 𝓞 F) (hy : y ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F)) = logNorm2 y := by
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have h1 := InfinitePlace.prod_eq_abs_norm (y : F)
  have h2 : ((Algebra.norm ℤ y : ℤ) : ℚ) = Algebra.norm ℚ (y : F) := Algebra.coe_norm_int y
  rw [← h2] at h1
  push_cast at h1
  unfold logNorm2
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hy').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

omit [NumberField F] in
theorem log_place_add_log_max_div (w : InfinitePlace F) (x y : F) (hy : y ≠ 0) :
    Real.log (w y) + Real.log (max 1 (w (x / y))) = Real.log (max (w x) (w y)) := by
  have hwy : 0 < w y := InfinitePlace.pos_iff.2 hy
  rw [← Real.log_mul hwy.ne' (lt_of_lt_of_le one_pos (le_max_left _ _)).ne', map_div₀,
    mul_max_of_nonneg _ _ hwy.le, mul_one, mul_div_cancel₀ _ hwy.ne', max_comm]

end ProjectiveHeightFromQuotientFormula

open ProjectiveHeightFromQuotientFormula in
theorem projective_height_of_quotient_formula : ProjectiveHeightFromQuotientFormula := by
  intro hPremise F _ _ x y hy
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  rw [hPremise F x y hy, ← sum_weighted_log_place_eq_log_norm y hy, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_add, log_place_add_log_max_div w _ _ hy']

end ArithmeticCore.SquarefreeHomogeneousForm

end
