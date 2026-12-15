/- Reading edition
Studies setting the first variable to one in binary homogeneous forms, proving it is
multiplicative, invertible by homogenization, preserves degree when the leading
coefficient survives, and preserves monicity and irreducibility of curve polynomials.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly

noncomputable section
namespace ArithmeticCore.D
open Polynomial

variable {K : Type} [Field K]

def mapFilt (d : ℕ) (c : K[X]) : BinaryPolynomial K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

theorem weight_one_fin_two2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem degree_fin_two (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_weight_one]; exact weight_one_fin_two2 m

theorem sum_exponents_eq_of_homogeneous {F : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_fin_two2]; exact hF (MvPolynomial.mem_support_iff.mp hm)

theorem dehomogenize_monomial3 (m : Fin 2 →₀ ℕ) (c : K) : dehomogenize2 (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [dehomogenize2, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Polynomial.algebraMap_apply]

theorem dehomogenize_eq_sum (F : BinaryPolynomial K) : dehomogenize2 F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  simp only [dehomogenize2, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenize_monomial3 m _

theorem dehomogenize_mul (F F' : BinaryPolynomial K) : dehomogenize2 (F * F') = dehomogenize2 F * dehomogenize2 F' := map_mul _ _ _

theorem homogenize_is_homogeneous4 (d : ℕ) (c : K[X]) : (mapFilt d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [degree_fin_two]; simp at hj ⊢; omega

theorem dehomogenize_homogenize2 {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) : dehomogenize2 (mapFilt d c) = c := by
  have e : dehomogenize2 (mapFilt d c) = ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [mapFilt, dehomogenize2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change dehomogenize2 _ = _
    rw [dehomogenize_monomial3]; simp
  rw [e]; conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem nat_degree_dehomogenize_le2 {F : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) : (dehomogenize2 F).natDegree ≤ d := by
  rw [dehomogenize_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := sum_exponents_eq_of_homogeneous hF hm; omega

theorem coeff_dehomogenize_top {F : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenize2 F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogenize_eq_sum, finset_sum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := sum_exponents_eq_of_homogeneous hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · have : m 0 = 0 := by omega
    simp [h, this]
  · have : m 0 ≠ 0 := by omega
    simp [h, zero_pow this]

theorem nat_degree_dehomogenize_eq2 {F : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) (hPairZeroOne : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (dehomogenize2 F).natDegree = d :=
  le_antisymm (nat_degree_dehomogenize_le2 hF) (le_natDegree_of_ne_zero (by rwa [coeff_dehomogenize_top hF]))

def evalAtCoordinateRatio : K[X] →+* FractionRing (BinaryPolynomial K) :=
  eval₂RingHom ((algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K))).comp MvPolynomial.C)
    (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 1) /
      algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0))

theorem algebra_map_x_zero_ne_zero : algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)))).mpr (MvPolynomial.X_ne_zero 0)

theorem eval_homogeneous_scale2 {F : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) :
    algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) F =
      algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ^ d * evalAtCoordinateRatio (dehomogenize2 F) := by
  have hx := (algebra_map_x_zero_ne_zero : algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ≠ 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogenize_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e := sum_exponents_eq_of_homogeneous hF hm
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow]
  simp only [evalAtCoordinateRatio, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.comp_apply, div_pow]
  rw [← e, pow_add]
  field_simp

theorem eq_of_dehomogenize_eq {F F' : BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) (hF' : F'.IsHomogeneous d)
    (h : dehomogenize2 F = dehomogenize2 F') : F = F' :=
  IsFractionRing.injective (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (by
    rw [eval_homogeneous_scale2 hF, eval_homogeneous_scale2 hF', h])

theorem homogenize_dvd_of_dvd_dehomogenize2 {D : BinaryPolynomial K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]} (hh : h ∣ dehomogenize2 D) :
    mapFilt h.natDegree h ∣ D := by
  by_cases h0 : dehomogenize2 D = 0
  · have : D = 0 := eq_of_dehomogenize_eq hD (MvPolynomial.isHomogeneous_zero _ _ _) (by rw [h0]; simp [dehomogenize2])
    rw [this]; exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hKNeZero : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
  have hHNeZero : h ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact h0 hk
  have hDegSumLe : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul hHNeZero hKNeZero, ← hk]; exact nat_degree_dehomogenize_le2 hD
  refine ⟨mapFilt (δ - h.natDegree) k, eq_of_dehomogenize_eq hD ?_ ?_⟩
  · have := (homogenize_is_homogeneous4 h.natDegree h).mul (homogenize_is_homogeneous4 (δ - h.natDegree) k)
    rwa [show h.natDegree + (δ - h.natDegree) = δ by omega] at this
  · rw [dehomogenize_mul, dehomogenize_homogenize2 le_rfl, dehomogenize_homogenize2 (by omega), hk]

theorem total_degree_homogenize {h : K[X]} (h0 : h ≠ 0) : (mapFilt h.natDegree h).totalDegree = h.natDegree :=
  (homogenize_is_homogeneous4 _ _).totalDegree fun e => h0 (by
    have := dehomogenize_homogenize2 (c := h) le_rfl; rw [e] at this; rw [← this]; simp [dehomogenize2])

theorem coeff_dehomogenizePermuted (G : (BinaryPolynomial K)[X]) (i : ℕ) : (dehomogenizePermuted G).coeff i = dehomogenize2 (G.coeff i) := by
  simp [dehomogenizePermuted, dehomogenize2]

theorem dehomogenize_permuted_monic {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : (dehomogenizePermuted G).Monic := hG.monic.map _

theorem nat_degree_dehomogenize_permuted {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : (dehomogenizePermuted G).natDegree = N := by
  rw [dehomogenizePermuted, hG.monic.natDegree_map, hG.deg]

theorem scale_roots_dehomogenize_permuted {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    ((dehomogenizePermuted G).map evalAtCoordinateRatio).scaleRoots (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ^ a) =
      G.map (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_dehomogenizePermuted, (dehomogenize_permuted_monic hG).natDegree_map, nat_degree_dehomogenize_permuted hG]
  by_cases hi : i ≤ N
  · rw [eval_homogeneous_scale2 (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp [dehomogenize2]

theorem irreducible_dehomogenize_permuted {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (hi : Irreducible G) :
    Irreducible (dehomogenizePermuted G) := by
  have hMapIrreducible : Irreducible (G.map (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)))) :=
    (hG.monic.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hG.monic hG.deg]; exact isUnit_one)
  refine ((dehomogenize_permuted_monic hG).irreducible_iff_natDegree).mpr ⟨fun h1 => ?_, fun f g hf hg hfg => ?_⟩
  · have := nat_degree_dehomogenize_permuted hG; rw [h1, natDegree_one] at this; exact hN this.symm
  have hMapEq : G.map (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K))) =
      (f.map evalAtCoordinateRatio).scaleRoots (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ^ a) *
        (g.map evalAtCoordinateRatio).scaleRoots (algebraMap (BinaryPolynomial K) (FractionRing (BinaryPolynomial K)) (MvPolynomial.X 0) ^ a) := by
    rw [← scale_roots_dehomogenize_permuted hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map evalAtCoordinateRatio).leadingCoeff, (hg.map evalAtCoordinateRatio).leadingCoeff, mul_one]; exact one_ne_zero
  rcases hMapIrreducible.isUnit_or_isUnit hMapEq with hu | hu
  · left; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hf.natDegree_map] at this
  · right; have := natDegree_eq_zero_of_isUnit hu; rwa [natDegree_scaleRoots, hg.natDegree_map] at this

end ArithmeticCore.D
