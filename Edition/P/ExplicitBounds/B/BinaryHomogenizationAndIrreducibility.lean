/- Reading edition
Constructs binary homogenization, proves degree and divisibility formulas, and uses root
scaling over a fraction field to show that dehomogenization preserves irreducibility under
the curve hypotheses.
-/

import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

variable {K : Type} [Field K]

def homogenizeBinary2 (d : ℕ) (c : K[X]) : ArithmeticCore.D.BinaryPolynomial K :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j)
    + Finsupp.single 1 j) (c.coeff j)

private theorem weight_one_fin_two2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem exponent_sum_eq_of_homogeneous {F : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  rw [← weight_one_fin_two2]; exact hF (MvPolynomial.mem_support_iff.mp hm)

private theorem dehomogenize_binary_monomial (m : Fin 2 →₀ ℕ) (c : K) :
    dehomogenizeBinaryForm (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [dehomogenizeBinaryForm, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

private theorem dehomogenize_binary_eq_sum (F : ArithmeticCore.D.BinaryPolynomial K) :
    dehomogenizeBinaryForm F = ∑ m ∈ F.support, C (F.coeff m) * X ^ m 1 := by
  conv_lhs => rw [F.as_sum]
  rw [dehomogenizeBinaryForm, map_sum]
  exact Finset.sum_congr rfl fun m _ => dehomogenize_binary_monomial m _

private theorem dehomogenize_binary_mul (F F' : ArithmeticCore.D.BinaryPolynomial K) :
    dehomogenizeBinaryForm (F * F') = dehomogenizeBinaryForm F * dehomogenizeBinaryForm F' :=
  map_mul (MvPolynomial.aeval _) F F'

theorem homogenize_binary_is_homogeneous2 (d : ℕ) (c : K[X]) : (homogenizeBinary2 d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (weight_one_fin_two2 _).trans (by simp at hj ⊢; omega)

theorem dehomogenize_homogenize_binary {d : ℕ} {c : K[X]} (hc : c.natDegree ≤ d) :
    dehomogenizeBinaryForm (homogenizeBinary2 d c) = c := by
  rw [homogenizeBinary2, dehomogenizeBinaryForm, map_sum]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  refine Finset.sum_congr rfl fun j _ => (dehomogenize_binary_monomial _ _).trans ?_
  simp [C_mul_X_pow_eq_monomial]

theorem nat_degree_dehomogenize_binary_le {F : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenizeBinaryForm F).natDegree ≤ d := by
  rw [dehomogenize_binary_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := exponent_sum_eq_of_homogeneous hF hm
  omega

private theorem top_coeff_dehomogenize_binary {F : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ}
    (hF : F.IsHomogeneous d) : (dehomogenizeBinaryForm F).coeff d = MvPolynomial.eval ![0, 1] F := by
  rw [dehomogenize_binary_eq_sum, finsetSum_coeff, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := exponent_sum_eq_of_homogeneous hF hm
  rw [coeff_C_mul_X_pow, Finset.prod_subset (Finset.subset_univ m.support) (fun i _ hi => by
    rw [Finsupp.mem_support_iff, not_not] at hi; rw [hi, pow_zero]), Fin.prod_univ_two]
  by_cases h : d = m 1
  · simp [h, show m 0 = 0 by omega]
  · simp [h, zero_pow (show m 0 ≠ 0 by omega)]

theorem nat_degree_dehomogenize_binary_eq {F : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] F ≠ 0) :
    (dehomogenizeBinaryForm F).natDegree = d :=
  (nat_degree_dehomogenize_binary_le hF).antisymm
    (le_natDegree_of_ne_zero (by rwa [top_coeff_dehomogenize_binary hF]))

private def firstVariableInFractionRing : FractionRing (ArithmeticCore.D.BinaryPolynomial K) :=
  algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K)) (MvPolynomial.X 0)

private def fractionEmbedding2 : K[X] →+* FractionRing (ArithmeticCore.D.BinaryPolynomial K) :=
  eval₂RingHom ((algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial
      K))).comp MvPolynomial.C)
    (algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K))
        (MvPolynomial.X 1) / firstVariableInFractionRing)

private theorem algebraMap_eq_pow_mul {F : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K)) F =
      firstVariableInFractionRing ^ d * fractionEmbedding2 (dehomogenizeBinaryForm F) := by
  have hx : (firstVariableInFractionRing : FractionRing (ArithmeticCore.D.BinaryPolynomial K)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero 0)
  conv_lhs => rw [F.as_sum]
  rw [dehomogenize_binary_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    map_mul, map_pow, map_pow, ← exponent_sum_eq_of_homogeneous hF hm, pow_add]
  simp only [fractionEmbedding2, firstVariableInFractionRing, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
    RingHom.comp_apply, div_pow] at hx ⊢
  field_simp

private theorem homogeneous_eq_of_dehomogenize_eq2 {F F' : ArithmeticCore.D.BinaryPolynomial K} {d : ℕ} (hF : F.IsHomogeneous d)
    (hF' : F'.IsHomogeneous d) (h : dehomogenizeBinaryForm F = dehomogenizeBinaryForm F') : F = F' :=
  IsFractionRing.injective (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K)) (by
    rw [algebraMap_eq_pow_mul hF, algebraMap_eq_pow_mul hF', h])

theorem homogenize_dvd_of_dvd_dehomogenize {D : ArithmeticCore.D.BinaryPolynomial K} {δ : ℕ} (hD : D.IsHomogeneous δ) {h : K[X]}
    (hh : h ∣ dehomogenizeBinaryForm D) :
    homogenizeBinary2 h.natDegree h ∣ D := by
  by_cases h0 : dehomogenizeBinaryForm D = 0
  · rw [homogeneous_eq_of_dehomogenize_eq2 hD (MvPolynomial.isHomogeneous_zero _ _ _)
      (by rw [h0, dehomogenizeBinaryForm, map_zero])]
    exact dvd_zero _
  obtain ⟨k, hk⟩ := hh
  have hKNeZero : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, mul_zero])
  have hHNeZero : h ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_mul])
  have hDegreeSumLe : h.natDegree + k.natDegree ≤ δ := by
    rw [← natDegree_mul hHNeZero hKNeZero, ← hk]; exact nat_degree_dehomogenize_binary_le hD
  refine ⟨homogenizeBinary2 (δ - h.natDegree) k, homogeneous_eq_of_dehomogenize_eq2 hD ?_ ?_⟩
  · have := (homogenize_binary_is_homogeneous2 h.natDegree h).mul
      (homogenize_binary_is_homogeneous2 (δ - h.natDegree) k)
    rwa [Nat.add_sub_cancel' (by omega)] at this
  · rw [dehomogenize_binary_mul, dehomogenize_homogenize_binary le_rfl,
      dehomogenize_homogenize_binary (by omega), hk]

theorem total_degree_homogenize_binary {h : K[X]} (h0 : h ≠ 0) :
    (homogenizeBinary2 h.natDegree h).totalDegree = h.natDegree :=
  (homogenize_binary_is_homogeneous2 _ _).totalDegree fun e => h0 (by
    rw [← dehomogenize_homogenize_binary (c := h) le_rfl, e, dehomogenizeBinaryForm, map_zero])

theorem coeff_dehomogenize2 (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) (i : ℕ) :
    (dehomogenize G).coeff i = dehomogenizeBinaryForm (G.coeff i) := by
  simp [dehomogenize, dehomogenizeBinaryForm]

theorem dehomogenize_monic {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]} (hG : ArithmeticCore.D.WeightedMonicForm a N G) :
    (dehomogenize G).Monic :=
  hG.monic.map _

theorem nat_degree_dehomogenize_eq {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]} (hG :
    ArithmeticCore.D.WeightedMonicForm a N G) :
    (dehomogenize G).natDegree = N := by
  rw [dehomogenize, hG.monic.natDegree_map, hG.deg]

private theorem scale_roots_dehomogenize_eq_map {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) :
    ((dehomogenize G).map fractionEmbedding2).scaleRoots (firstVariableInFractionRing ^ a) =
      G.map (algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K))) := by
  ext i
  rw [coeff_scaleRoots, coeff_map, coeff_map, coeff_dehomogenize2,
    (dehomogenize_monic hG).natDegree_map, nat_degree_dehomogenize_eq hG]
  by_cases hi : i ≤ N
  · rw [algebraMap_eq_pow_mul (hG.hom i hi), ← pow_mul, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    simp [dehomogenizeBinaryForm]

theorem irreducible_dehomogenize {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]} (hG : ArithmeticCore.D.WeightedMonicForm a N G)
    (hi : Irreducible G) :
    Irreducible (dehomogenize G) := by
  have hMapIrreducible : Irreducible (G.map (algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing
      (ArithmeticCore.D.BinaryPolynomial K)))) :=
    hG.monic.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hN : N ≠ 0 := by
    rintro rfl
    exact hi.not_isUnit (eq_one_of_monic_natDegree_zero hG.monic hG.deg ▸ isUnit_one)
  refine (dehomogenize_monic hG).irreducible_iff_natDegree.mpr
    ⟨fun h1 => hN (by rw [← nat_degree_dehomogenize_eq hG, h1, natDegree_one]), fun f g hf hg hfg => ?_⟩
  have hMapGEq : G.map (algebraMap (ArithmeticCore.D.BinaryPolynomial K) (FractionRing (ArithmeticCore.D.BinaryPolynomial K))) =
      (f.map fractionEmbedding2).scaleRoots (firstVariableInFractionRing ^ a) *
        (g.map fractionEmbedding2).scaleRoots (firstVariableInFractionRing ^ a) := by
    rw [← scale_roots_dehomogenize_eq_map hG, ← hfg, Polynomial.map_mul, mul_scaleRoots']
    rw [(hf.map _).leadingCoeff, (hg.map _).leadingCoeff, mul_one]
    exact one_ne_zero
  refine (hMapIrreducible.isUnit_or_isUnit hMapGEq).imp (fun hu => ?_) (fun hu => ?_)
  · rw [← hf.natDegree_map fractionEmbedding2, ← natDegree_scaleRoots _ (firstVariableInFractionRing ^ a)]
    exact natDegree_eq_zero_of_isUnit hu
  · rw [← hg.natDegree_map fractionEmbedding2, ← natDegree_scaleRoots _ (firstVariableInFractionRing ^ a)]
    exact natDegree_eq_zero_of_isUnit hu

end ArithBounds.Curves2
