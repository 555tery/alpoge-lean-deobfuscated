/- Reading edition
Characterizes integral polynomial evaluations by coefficient integrality for
transcendental reductions and power frames, then descends bounded bivariate
representations across a field pushout.
-/

module
public import P.Arithmetic.D.DescentAndUnitNormalization

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

private theorem aeval_aeval_eq_eval_map5 {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B)
    (A : S[X][Y]) : aevalAeval x y A = (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : S[X][Y] →ₐ[S] B) : S[X][Y] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : S[X] →ₐ[S] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : S[X][Y] →+* B => φ A) h

private theorem aeval_aeval_eq_sum_fin {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B) {n : ℕ}
    {A : S[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A = ∑ j : Fin n, aeval x (A.coeff j) * y ^ (j : ℕ) := by
  rcases eq_or_ne A 0 with rfl | h0
  · simp
  have hN : (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).natDegree < n :=
    natDegree_map_le.trans_lt ((natDegree_lt_iff_degree_lt h0).mpr hA)
  rw [aeval_aeval_eq_eval_map5, eval_eq_sum_range' hN, ← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

theorem IsFrame2.aeval_aeval_mem_iff_coeff_mem {x y : L} {n : ℕ} (h : R.IsFrame2 x fun j : Fin n => y ^ (j : ℕ))
    {A : k[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A ∈ R.W ↔ ∀ j i, (A.coeff j).coeff i ∈ R.baseValuationSubring := by
  rw [aeval_aeval_eq_sum_fin x y hA]
  constructor
  · intro hW j i
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one]
    by_cases hj : j < n
    · exact (h.valuation_coeff_le_sum (fun j : Fin n => A.coeff j) ⟨j, hj⟩ i).trans (mem_iff_valuation_le_one.mp hW)
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      simp
  · intro hc
    refine R.W.sum_mem fun j _ => mul_mem ?_ (h.mem j)
    obtain ⟨q, hq, -⟩ := exists_poly_lift_of_coeff_mem (R := R) (hc j)
    rw [← hq, aeval_map_algebraMap]
    exact (aeval_mem_and_reduce_aeval h.regular4.mem q).1

theorem exists_bivariate_over_base_valuation {A : k[X][Y]} (hA : ∀ j i, (A.coeff j).coeff i ∈ R.baseValuationSubring) :
    ∃ A' : R.baseValuationSubring[X][Y], A'.map (mapRingHom (algebraMap R.baseValuationSubring k)) = A := by
  have hl : A ∈ lifts (mapRingHom (algebraMap R.baseValuationSubring k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    obtain ⟨q, hq, -⟩ := exists_poly_lift_of_coeff_mem (R := R) (hA j)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  exact (mem_lifts A).1 hl

theorem aeval_mem_iff_coeff_mem3 {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) {p : k[X]} :
    aeval x p ∈ R.W ↔ ∀ i, p.coeff i ∈ R.baseValuationSubring := by
  have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_transcendental hx).le
  constructor
  · intro hW i
    rw [ValuationSubring.mem_comap, mem_iff_valuation_le_one]
    exact ((valuation_aeval_eq_max_coeff hx p).1 i).trans (mem_iff_valuation_le_one.mp hW)
  · intro hc
    obtain ⟨q, hq, -⟩ := exists_poly_lift_of_coeff_mem (R := R) hc
    rw [← hq, aeval_map_algebraMap]
    exact (aeval_mem_and_reduce_aeval hxW q).1

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebra_map_aeval_aeval2 (x y : K) (A : F[X][Y]) :
    algebraMap K L (aevalAeval x y A) =
      aevalAeval (algebraMap K L x) (algebraMap K L y) (A.map (mapRingHom (algebraMap F k))) := by
  have h : (algebraMap K L).comp ((aevalAeval x y : F[X][Y] →ₐ[F] K) : F[X][Y] →+* K) =
      ((aevalAeval (algebraMap K L x) (algebraMap K L y) : k[X][Y] →ₐ[k] L) : k[X][Y] →+* L).comp
        (mapRingHom (mapRingHom (algebraMap F k))) := by
    refine ringHom_ext (fun p => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, aevalAeval_C, coe_mapRingHom, map_C, aeval_map_algebraMap]
      exact (aeval_algebraMap_apply L x p).symm
    · simp
  exact congrArg (fun φ : F[X][Y] →+* L => φ A) h

theorem IsFrame2.mapped_aeval_aeval_mem_iff_coeff_mem {x y : K} {n : ℕ}
    (h : R.IsFrame2 (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : F[X][Y]}
    (hA : A.degree < n) :
    algebraMap K L (aevalAeval x y A) ∈ R.W ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  have hA' : (A.map (mapRingHom (algebraMap F k))).degree < n := degree_map_le.trans_lt hA
  rw [algebra_map_aeval_aeval2 (k := k), h.aeval_aeval_mem_iff_coeff_mem hA']
  simp only [coeff_map, coe_mapRingHom, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

theorem mapped_aeval_mem_iff_coeff_mem {x : K} (hx : Transcendental residueField6 (R.residueMap8 (algebraMap K L x))) {p : F[X]} :
    algebraMap K L (aeval x p) ∈ R.W ↔ ∀ i, algebraMap F L (p.coeff i) ∈ R.W := by
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap k, aeval_mem_iff_coeff_mem3 hx]
  simp only [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

variable (F) in
theorem IsFrame2.exists_bivariate_descent_of_pushout [Algebra.IsPushout F K k L] {x y f : K} {n : ℕ}
    (h : R.IsFrame2 (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : k[X][Y]}
    (hA : A.degree < n) (hf : aevalAeval (algebraMap K L x) (algebraMap K L y) A = algebraMap K L f) :
    ∃ A' : F[X][Y], A'.map (mapRingHom (algebraMap F k)) = A ∧ aevalAeval x y A' = f := by
  have h' : R.IsFrame2 (algebraMap K L x) fun j : Fin n => algebraMap K L (y ^ (j : ℕ)) := by
    simpa only [map_pow] using h
  have hc : algebraMap K L f =
      ∑ j : Fin n, aeval (algebraMap K L x) (A.coeff j) * algebraMap K L (y ^ (j : ℕ)) := by
    rw [← hf, aeval_aeval_eq_sum_fin _ _ hA]
    simp only [map_pow]
  obtain ⟨c', hc'⟩ := h'.exists_coeffs_over_base_field (y := fun j : Fin n => y ^ (j : ℕ)) F hc
  have hl : A ∈ lifts (mapRingHom (algebraMap F k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    by_cases hj : j < n
    · exact ⟨c' ⟨j, hj⟩, hc' ⟨j, hj⟩⟩
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      exact ⟨0, map_zero _⟩
  obtain ⟨A', rfl⟩ := (mem_lifts A).1 hl
  refine ⟨A', rfl, (algebraMap K L).injective ?_⟩
  rw [algebra_map_aeval_aeval2 (k := k), hf]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
