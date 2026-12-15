/- Reading edition
Controls coefficients under integral normalization and lifts generated field elements to
fractions to derive base field quotient bounds from monic polynomial root estimates.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace ParameterFieldQuotientBound

variable {σ : Type}

def coeffAbsSum3 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_abs_sum_eq_sum_superset (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffAbsSum3 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_abs_sum_add_le2 (P Q : MvPolynomial σ ℤ) : coeffAbsSum3 (P + Q) ≤ coeffAbsSum3 P + coeffAbsSum3 Q := by
  classical
  rw [coeff_abs_sum_eq_sum_superset (P + Q) (P.support ∪ Q.support) support_add,
    coeff_abs_sum_eq_sum_superset P _ Finset.subset_union_left, coeff_abs_sum_eq_sum_superset Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_abs_sum_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffAbsSum3 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum3]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_abs_sum_add_le2 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_abs_sum_monomial (m : σ →₀ ℕ) (c : ℤ) : coeffAbsSum3 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffAbsSum3]
  · simp [coeffAbsSum3, support_monomial, hc]

theorem coeff_abs_sum_mul_le (P Q : MvPolynomial σ ℤ) : coeffAbsSum3 (P * Q) ≤ coeffAbsSum3 P * coeffAbsSum3 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_abs_sum_sum_le _ _).trans ?_
  unfold coeffAbsSum3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_abs_sum_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coeff_abs_sum_monomial, Int.natAbs_mul]

theorem coeff_abs_sum_one : coeffAbsSum3 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', coeff_abs_sum_monomial]
  rfl

theorem coeff_abs_sum_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : coeffAbsSum3 (P ^ k) ≤ coeffAbsSum3 P ^ k := by
  induction k with
  | zero => simp [coeff_abs_sum_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_abs_sum_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem bounded_mono93 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (h : g ≤ g') : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coeffAbsSum3 (1 : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [coeff_abs_sum_one]
  exact Nat.one_le_two_pow

theorem bounded_mul_pow {g : ℕ} {c a : MvPolynomial σ ℤ} (hc : Bounded2 g c) (ha : Bounded2 g a) (m : ℕ) :
    Bounded2 (g + m * g) (c * a ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hc.1 ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ha.1))), ?_⟩
  change coeffAbsSum3 (c * a ^ m) ≤ _
  refine (coeff_abs_sum_mul_le _ _).trans ((Nat.mul_le_mul hc.2 ((coeff_abs_sum_pow_le _ _).trans
    (Nat.pow_le_pow_left ha.2 m))).trans (le_of_eq ?_))
  rw [← pow_mul, ← pow_add, Nat.mul_comm g m]

theorem bounded_coeff_option_equiv_left5 {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) (k : ℕ) :
    Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  constructor
  · by_cases hk : k ≤ H.totalDegree
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_optionEquivLeft_add_le ℤ σ H k hk).trans hH.1)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, totalDegree_zero]
      · exact Nat.zero_le _
      · rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans_lt (Nat.lt_of_not_le hk)
  · refine le_trans ?_ hH.2
    have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) := by
      intro d d' h
      ext i
      simpa using DFunLike.congr_fun h (some i)
    change ∑ d ∈ _, _ ≤ _
    simp_rw [optionEquivLeft_coeff_coeff]
    rw [← Finset.sum_image (f := fun u => (H.coeff u).natAbs) (fun d _ d' _ h => hinj h)]
    refine Finset.sum_le_sum_of_subset fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
    exact mem_support_iff.mpr hd

theorem option_equiv_left_nat_degree_le {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) :
    (optionEquivLeft ℤ σ H).natDegree ≤ g := by
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree H none).trans hH.1

theorem integral_normalization_coeff_bound {g : ℕ} {H : MvPolynomial (Option σ) ℤ} (hH : Bounded2 g H) :
    UnivariateCoefficientBound (g + g * g) (optionEquivLeft ℤ σ H).integralNormalization := by
  classical
  have hn := option_equiv_left_nat_degree_le hH
  refine ⟨Polynomial.natDegree_integralNormalization.le.trans (hn.trans (Nat.le_add_right _ _)), fun k => ?_⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · exact bounded_one _
  · refine bounded_mono93 (bounded_mul_pow (bounded_coeff_option_equiv_left5 hH k)
      (bounded_coeff_option_equiv_left5 hH _) _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hn)

theorem eval_two_option_equiv_left2 {K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) : MvPolynomial σ ℤ →+* K) x =
        aeval (fun o : Option σ => o.elim x y) H := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o
    · rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    · rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]; simp

theorem aeval_base_injective (E : IndependentParameterField) :
    Function.Injective ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) :=
  E.indep.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))

theorem self_and_growth_add_sq_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g ≤ G' g ∧ G (g + g * g) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hL.1.2 b))
  have hSelfLeIterate : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact fun b => le_rfl
    | succ k ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hle _)
  refine ⟨(hSelfLeIterate 99 g).trans (hL.2 g), ?_⟩
  have hsq : g + g * g ≤ G g := by
    refine le_trans ?_ (hL.1.2 g)
    calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc G (g + g * g) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hL.1.1 hsq
    _ ≤ G^[2] (G^[97] g) := (hL.1.1.iterate 2) (hSelfLeIterate 97 g)
    _ = G^[99] g := (Function.iterate_add_apply G 2 97 g).symm
    _ ≤ G' g := hL.2 g

theorem exists_fraction_lift_of_mem_gen (E : IndependentParameterField) {x : E.K} (hx : x ∈ gen E.y) :
    ∃ ξ : FractionRing (MvPolynomial E.τ ℤ), IsFractionRing.lift (aeval_base_injective E) ξ = x := by
  let φ : FractionRing (MvPolynomial E.τ ℤ) →+* E.K := IsFractionRing.lift (aeval_base_injective E)
  let T : IntermediateField ℚ E.K := φ.fieldRange.toIntermediateField fun q => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
  have hle : gen E.y ≤ T := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (X i), by rw [IsFractionRing.lift_algebraMap]; simp⟩)
  exact RingHom.mem_fieldRange.mp (hle hx)

theorem exists_polynomial_root_of_monic (E : IndependentParameterField) {x : E.K} (hx : x ∈ gen E.y) {W : Polynomial (MvPolynomial E.τ ℤ)}
    (hW : W.Monic) (a : MvPolynomial E.τ ℤ)
    (hWx : W.eval₂ ((aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K) : MvPolynomial E.τ ℤ →+* E.K) (aeval E.y a * x) = 0) :
    ∃ q, W.eval q = 0 ∧ aeval E.y a * x = aeval E.y q := by
  obtain ⟨ξ, hξ⟩ := exists_fraction_lift_of_mem_gen E hx
  have hφ : ∀ r, IsFractionRing.lift (aeval_base_injective E)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) r) = aeval E.y r :=
    IsFractionRing.lift_algebraMap (aeval_base_injective E)
  have hWEvalZero4 : W.eval₂ (algebraMap _ _)
      (algebraMap (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) a * ξ) = 0 := by
    apply (IsFractionRing.lift (aeval_base_injective E)).injective
    rw [Polynomial.hom_eval₂, map_mul, hφ, hξ, map_zero]
    convert hWx using 2
    exact RingHom.ext hφ
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (⟨W, hW, hWEvalZero4⟩ : IsIntegral (MvPolynomial E.τ ℤ) (algebraMap _ (FractionRing (MvPolynomial E.τ ℤ)) a * ξ))
  refine ⟨q, IsFractionRing.injective (MvPolynomial E.τ ℤ) (FractionRing (MvPolynomial E.τ ℤ)) ?_, ?_⟩
  · rw [map_zero, ← Polynomial.eval₂_at_apply, hq]
    exact hWEvalZero4
  · rw [← hφ q, hq, map_mul, hφ, hξ]

end ParameterFieldQuotientBound

open ParameterFieldQuotientBound in
theorem base_quotient_bound_of_root_bound : ParameterQuotientOfMonicRootBound := by
  intro G G' hL hRoot5 E g x hcard hx hxs
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hxs
  have hψ := aeval_base_injective E
  have hP0 : optionEquivLeft ℤ E.τ H ≠ 0 := fun h =>
    hHNonneg ((optionEquivLeft ℤ E.τ).injective (h.trans (map_zero _).symm))
  have hPx := (eval_two_option_equiv_left2 E.y x H).trans hHx
  have hdeg : 1 ≤ (optionEquivLeft ℤ E.τ H).natDegree := by
    by_contra h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (Nat.lt_of_not_le h))
    rw [hC, Polynomial.eval₂_C] at hPx
    exact hP0 (by rw [hC, hψ (hPx.trans (map_zero _).symm), map_zero])
  have ha : aeval E.y (optionEquivLeft ℤ E.τ H).leadingCoeff ≠ 0 := fun h =>
    hP0 (Polynomial.leadingCoeff_eq_zero.mp (hψ (h.trans (map_zero _).symm)))
  obtain ⟨q, hWitness29, hq⟩ := exists_polynomial_root_of_monic E hx (Polynomial.monic_integralNormalization hP0)
    (optionEquivLeft ℤ E.τ H).leadingCoeff
    ((Polynomial.integralNormalization_eval₂_leadingCoeff_mul hdeg _ x).trans (by rw [hPx, mul_zero]))
  have hqb := hRoot5 (g + g * g) E.τ _ q (hcard.trans (Nat.le_add_right _ _))
    (Polynomial.monic_integralNormalization hP0) (integral_normalization_coeff_bound hErrorBound) hWitness29
  obtain ⟨hg, hG⟩ := self_and_growth_add_sq_le_lift hL g
  exact ⟨q, _, bounded_mono93 hqb hG, bounded_mono93 (bounded_coeff_option_equiv_left5 hErrorBound _) hg, ha, hq⟩

end ArithmeticCore.V.Vojta.Size2
