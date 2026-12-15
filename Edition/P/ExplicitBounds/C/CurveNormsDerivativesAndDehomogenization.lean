/- Reading edition
Defines norms and directional derivatives over commutative rings, proves compatibility
with coefficient maps, and establishes homogeneity and degree bounds for curve polynomials
and their specializations.
-/

import P.ExplicitBounds.B.BinaryFormDehomogenization
import P.ExplicitBounds.B.BivariateCoefficientVectorEncoding
import P.ExplicitBounds.W.WeightedHomogeneityOfCompanionNorms
import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section

def dataHeight {F : Type} [Field F] [NumberField F] (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) : ℝ :=
  1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam + Real.log |(discr F : ℝ)|

abbrev mapToField {F : Type} [Field F] [NumberField F] (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (BinaryPolynomial F)[X] :=
  poly4.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduceModP {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
        (BinaryPolynomial (PrimeFieldClosure p))[X] :=
  (poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)

theorem reduce_eq_map_comp {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceModP σ G = G.map (MvPolynomial.map (wittReduction.comp σ)) := by
  rw [reduceModP, Polynomial.map_map]
  congr 1
  ext <;> simp

def adjoinRootNorm {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem map_adjoin_root_norm :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (adjoinRootNorm G H) =
        adjoinRootNorm (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => ArithBounds.map_norm_adjoin_root (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem ht_nonneg (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_zero : StatementData.ht (0 : F) = 0 := by
  simp [StatementData.ht]

theorem polyHeight_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ multivariateCoeffHeightSum P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

theorem nested_coeff_height_sum_nonneg (G : (BinaryPolynomial F)[X]) : 0 ≤ nestedCoeffHeightSum G :=
  Finset.sum_nonneg fun _ _ => polyHeight_nonneg _

theorem univariate_coeff_height_sum_nonneg (f : F[X]) : 0 ≤ univariateCoeffHeightSum f :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

end

theorem log_abs_discr_nonneg4 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def coeffPartialDerivative (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def directionalDerivative3 (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * coeffPartialDerivative 0 G + C (MvPolynomial.C β) * coeffPartialDerivative 1 G +
    C lam * derivative G

private theorem coeff_partial_derivative_apply (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (coeffPartialDerivative i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [coeffPartialDerivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeff_eq_zero_of_gt_degree_bound {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem nat_cast_add_one_eq_constant (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem coeff_directional_derivative (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (directionalDerivative3 G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [directionalDerivative3, coeff_add, coeff_C_mul, coeff_partial_derivative_apply, coeff_derivative]

theorem map_directional_derivative {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (directionalDerivative3 G α β lam).map (MvPolynomial.map f) =
      directionalDerivative3 (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, coeff_directional_derivative, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem directional_derivative_coeff_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (directionalDerivative3 G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_gt_degree_bound hG h, map_zero]
  simp [coeff_directional_derivative, hp, coeff_eq_zero_of_gt_degree_bound hG (Nat.lt_succ_of_le hi)]

theorem directional_derivative_coeff_hom {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((directionalDerivative3 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have hCoeffHomogeneous := hG.coeffHomogeneous i hi.le
    have hd := (lambdaHomogeneous.mul ((hG.coeffHomogeneous (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [coeff_directional_derivative, nat_cast_add_one_eq_constant]
    rw [h1] at hCoeffHomogeneous
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (pderiv_is_homogeneous hCoeffHomogeneous k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [directional_derivative_coeff_zero hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem admissible_map_to_field {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) (φ : R →+* K) :
    WeightedMonicForm a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.coeffHomogeneous i hi).map φ

theorem map_ringHom {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (BinaryPolynomial K)[X]}
    (hG : WeightedMonicForm a N G) : WeightedMonicForm a N (G.map (MvPolynomial.map f)) :=
  admissible_map_to_field ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem of_integral3 {a N : ℕ} {poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicFormOverRing
    a N poly4) :
    WeightedMonicForm a N (mapToField poly4) :=
  admissible_map_to_field hG _

end

section

theorem of_map_injective2 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : WeightedMonicFormOverRing a N (G.map (MvPolynomial.map f))) : WeightedMonicFormOverRing a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => is_homogeneous_of_map_injective hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.coeffHomogeneous i hi

theorem coeff_total_degree_le2 {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.coeffHomogeneous i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeff_eq_zero_of_gt_degree_bound hG hi]

end

section
variable {R : Type} [CommRing R]

theorem support_index_and_degree_eq {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, exponent_sum_eq_degree (hG.coeffHomogeneous i hi) hm⟩
  · simp [coeff_eq_zero_of_gt_degree_bound hG hi] at hm

theorem degree_le_of_mem_support {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (support_index_and_degree_eq hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem coeff_derivative2 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, nat_cast_add_one_eq_constant]

theorem derivative_coeff_isHomogeneous {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative2]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.coeffHomogeneous (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_eq_zero_of_gt_degree_bound hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_zero_of_le {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [coeff_derivative2, coeff_eq_zero_of_gt_degree_bound hG (Nat.lt_succ_of_le hi), mul_zero]

theorem coeff_pderivCoeffs (i : Fin 2) (G : (BinaryPolynomial K)[X]) (n : ℕ) :
    (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  coeff_partial_derivative_apply i G n

private theorem of_homogeneous2 {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : WeightedMonicFormOverRing a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem discriminant_isHomogeneous {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    (normInAdjoinRoot G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  upper_companion_is_homogeneous hG (derivative_coeff_isHomogeneous (of_homogeneous2 hG)) fun i hi =>
    derivative_coeff_zero_of_le (of_homogeneous2 hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem resultant_isHomogeneous2 {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    (ha : 1 ≤ a) {lam : BinaryPolynomial K} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (α β : K) :
    (normInAdjoinRoot G (weightedDirectionalDerivative G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine upper_companion_is_homogeneous hG
    (directional_derivative_coeff_hom (of_homogeneous2 hG) ha lambdaHomogeneous α β) fun i hi => ?_
  refine directional_derivative_coeff_zero (of_homogeneous2 hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem discriminant_ne_zero3 {a N : ℕ} {G : (BinaryPolynomial K)[X]} {α β : K} {lam : BinaryPolynomial K}
    (hD : WeightedCurveData a N G α β lam) : normInAdjoinRoot G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hNLeNProduct : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases hCompanionZero : normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [hCompanionZero]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(resultant_isHomogeneous2 hD.form ha hD.lambdaHomogeneous α β).totalDegree hCompanionZero] at h
    omega

theorem eval_scale {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiLeN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_scaled_of_is_homogeneous (hG.hom i hiLeN), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel hiLeN], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def dehomogenizeOverRing (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem dehomogenize_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    dehomogenizeOverRing (G.map (MvPolynomial.map φ)) = (dehomogenizeOverRing G).map (mapRingHom
        φ) := by
  rw [dehomogenizeOverRing, dehomogenizeOverRing, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem specialized_coeff_dehomogenize (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    bivariateCoeff (dehomogenizeOverRing G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [bivariateCoeff, dehomogenizeOverRing, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem dehomogenized_coeff_degree_le {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) (i : ℕ) : ((dehomogenizeOverRing G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := specialized_coeff_dehomogenize G i j
  rw [bivariateCoeff] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (support_index_and_degree_eq hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem dehomogenized_bidegree_bound {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicFormOverRing a N G) : HasBidegreeBound N (a * N) (dehomogenizeOverRing G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (dehomogenized_coeff_degree_le hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem dehomogenize_properties {K : Type} [Field K] {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    (Curves2.dehomogenize G).Monic ∧ (Curves2.dehomogenize G).natDegree = N ∧ HasBidegreeBound N (a * N)
        (Curves2.dehomogenize G) ∧
      HasWeightedDegreeBound a (a * N : ℕ) (Curves2.dehomogenize G) := by
  have hMappedDegreeEqN : (Curves2.dehomogenize G).natDegree = N :=
      by rw [Curves2.dehomogenize, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, hMappedDegreeEqN, dehomogenized_bidegree_bound (of_homogeneous2 hG),
    fun i hi => ?_⟩
  have hiLeN : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (hMappedDegreeEqN ▸ h))
  have h1 := dehomogenized_coeff_degree_le (of_homogeneous2 hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiLeN]
  have h3 : ((Curves2.dehomogenize G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem eval_jointPolynomial {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (fiveVariableEmbedding G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [fiveVariableEmbedding, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem totalDegree_jointPolynomial_le {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : WeightedMonicFormOverRing a N G) : (fiveVariableEmbedding
        G).totalDegree ≤ a * N := by
  rw [fiveVariableEmbedding, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have hiLeN : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.coeffHomogeneous i hiLeN).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hiLeN
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end ArithBounds.Curves2
