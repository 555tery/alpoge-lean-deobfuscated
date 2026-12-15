/- Reading edition
Shows that derivations integral on a parameter preserve integral rational functions and,
under a power frame and separating reduction, the entire valuation ring.
-/

module
public import P.Arithmetic.R.ReductionFramesAndIntegralCoordinates

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem deriv_mem_of_mem_simple_adjoin {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) (d : Derivation k L L)
    (hd : d x ∈ R.W) {c : L} (hc : c ∈ k⟮x⟯) (hW : c ∈ R.W) : d c ∈ R.W := by
  obtain ⟨a, b, hb, rfl⟩ := exists_integral_fraction_unit_denom hx hc hW
  have hxW : x ∈ R.W := mem_iff_valuation_le_one.mpr (valuation_eq_one_of_transcendental hx).le
  have hd' : ∀ p : R.baseValuationSubring[X], d (aeval x p) ∈ R.W := fun p => by
    rw [← aeval_map_algebraMap k, Derivation.map_aeval, derivative_map, aeval_map_algebraMap, smul_eq_mul]
    exact mul_mem (aeval_mem_and_reduce_aeval hxW _).1 hd
  have hInvBMem : (aeval x b)⁻¹ ∈ R.W := mem_iff_valuation_le_one.mpr (by rw [map_inv₀, hb, inv_one])
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem hInvBMem 2) (sub_mem (mul_mem (aeval_mem_and_reduce_aeval hxW b).1 (hd' a))
    (mul_mem (aeval_mem_and_reduce_aeval hxW a).1 (hd' b)))

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
private theorem nat_cast_mem_and_reduce (m : ℕ) : (m : L) ∈ R.W ∧ R.residueMap8 (m : L) = m := by
  refine ⟨natCast_mem R.W m, ?_⟩
  rw [show (m : L) = ((m : R.W) : L) by simp, reduce_coe, map_natCast]

omit [IsAlgClosed k] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem IsFrame2.deriv_mem_of_power_frame {x y : L} {n : ℕ} (h : R.IsFrame2 x fun j : Fin n => y ^ (j : ℕ)) (hy : y ∈ R.W)
    (hs : IsSeparatingElement residueField6 (R.residueMap8 x)) (d : Derivation k L L) (hd : d x ∈ R.W) {f : L} (hf : f ∈ R.W) :
    d f ∈ R.W := by
  classical
  have hxScale := h.regular4.transcendental
  have hyAux8 : ∀ j : ℕ, y ^ j ∈ R.W := fun j => pow_mem hy j
  obtain ⟨g, hMemW, hgy⟩ := h.exists_coeffs_of_fibrewise_span (pow_mem hy n)
  have hGTower : y ^ n = ∑ j : Fin n, (g j : L) * y ^ (j : ℕ) := by
    rw [hgy]
    simp only [Algebra.smul_def]
    rfl
  have third_joint_of_generation_and_bounds : ∀ j, d (g j : L) ∈ R.W := fun j => deriv_mem_of_mem_simple_adjoin hxScale d hd (g j).2 (hMemW j)
  set u : L := (n : L) * y ^ (n - 1) - ∑ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) with hu
  have key : u * d y = ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) := by
    have e := congrArg d hGTower
    simp only [Derivation.leibniz_pow, map_sum, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul,
      Finset.sum_add_distrib] at e
    rw [hu, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j _ =>
      show (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) * d y = (g j : L) * (((j : ℕ) : L) * (y ^ ((j : ℕ) - 1) * d y))
        by ring]
    linear_combination e
  set K := residueField6⟮R.residueMap8 x⟯
  let gb : Fin n → K := fun j => ⟨R.residueMap8 (g j), reduce_mem_simple_field hxScale (g j).2⟩
  have hgb : ∀ j, algebraMap K boundedField (gb j) = R.residueMap8 (g j) := fun _ => rfl
  let G : K[X] := X ^ n - ∑ j : Fin n, C (gb j) * X ^ (j : ℕ)
  have hGAux2 : G.Monic := monic_X_pow_sub (degree_sum_fin_lt _)
  have hDegreeEq : G.natDegree ≤ n := natDegree_le_of_degree_le
    ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) (degree_sum_fin_lt _).le))
  have hRootSum : ∀ j : Fin n, (g j : L) * y ^ (j : ℕ) ∈ R.W := fun j => mul_mem (hMemW j) (hyAux8 j)
  have hyEq3 : aeval (R.residueMap8 y) G = 0 := by
    have h0 : R.residueMap8 (y ^ n - ∑ j : Fin n, (g j : L) * y ^ (j : ℕ)) = 0 := by
      rw [← hGTower, sub_self, reduce_zero2]
    rw [reduce_sub (hyAux8 n) (R.W.sum_mem fun j _ => hRootSum j), reduce_pow2,
      reduce_sum2 fun j _ => hRootSum j] at h0
    simp only [G, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, hgb]
    rw [← h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [reduce_mul3 (hMemW j) (hyAux8 j), reduce_pow2]
  let b := Basis.mk h.linearIndependent h.span_eq_top.ge
  have : FiniteDimensional K boundedField := Module.Finite.of_basis b
  have hint : IsIntegral K (R.residueMap8 y) := .of_finite K _
  have htop : K⟮R.residueMap8 y⟯ = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hle : Submodule.span K (Set.range fun j : Fin n => R.residueMap8 (y ^ (j : ℕ))) ≤
        Subalgebra.toSubmodule (K⟮R.residueMap8 y⟯).toSubalgebra := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show R.residueMap8 (y ^ (j : ℕ)) ∈ K⟮R.residueMap8 y⟯
      rw [reduce_pow2]
      exact pow_mem (mem_adjoin_simple_self K _) _
    exact hle (h.span_eq_top ▸ Submodule.mem_top)
  have hMin2 : (minpoly K (R.residueMap8 y)).natDegree = n := by
    rw [← adjoin.finrank hint, htop, finrank_top', finrank_eq_card_basis b, Fintype.card_fin]
  have hGEq8 : G = minpoly K (R.residueMap8 y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hGAux2 (minpoly.dvd K _ hyEq3) (hDegreeEq.trans hMin2.ge)
  have := hs.2
  have hsep : G.Separable := by
    rw [hGEq8]
    exact Algebra.IsSeparable.isSeparable K (R.residueMap8 y)
  have hDerivative : aeval (R.residueMap8 y) (derivative G) ≠ 0 := hsep.aeval_derivative_ne_zero hyEq3
  have hPointwise : ∀ j : Fin n, (g j : L) * ((j : ℕ) : L) * y ^ ((j : ℕ) - 1) ∈ R.W := fun j =>
    mul_mem (mul_mem (hMemW j) (nat_cast_mem_and_reduce _).1) (hyAux8 _)
  have hUEval2 : R.residueMap8 u = aeval (R.residueMap8 y) (derivative G) := by
    rw [hu, reduce_sub (mul_mem (nat_cast_mem_and_reduce n).1 (hyAux8 _)) (R.W.sum_mem fun j _ => hPointwise j),
      reduce_mul3 (nat_cast_mem_and_reduce n).1 (hyAux8 _), (nat_cast_mem_and_reduce n).2, reduce_pow2,
      reduce_sum2 fun j _ => hPointwise j]
    simp only [G, derivative_X_pow, derivative_C_mul_X_pow, map_sub, map_mul,
      aeval_C, aeval_X_pow, map_sum, map_natCast, hgb]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [reduce_mul3 (mul_mem (hMemW j) (nat_cast_mem_and_reduce _).1) (hyAux8 _),
      reduce_mul3 (hMemW j) (nat_cast_mem_and_reduce _).1, (nat_cast_mem_and_reduce _).2, reduce_pow2]
  have hu1 : R.valuation4 u = 1 := reduce_ne_zero_iff_valuation_eq_one.mp (hUEval2 ▸ hDerivative)
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu1
  have hdy : d y ∈ R.W := by
    have hS : ∑ j : Fin n, y ^ (j : ℕ) * d (g j : L) ∈ R.W := R.W.sum_mem fun j _ => mul_mem (hyAux8 _) (third_joint_of_generation_and_bounds j)
    have e : d y = (∑ j : Fin n, y ^ (j : ℕ) * d (g j : L)) / u :=
      eq_div_of_mul_eq hu0 (by rw [mul_comm]; exact key)
    rw [e]
    exact (div_mem_and_reduce_div hS hu1).1
  obtain ⟨c, hCoeff4, rfl⟩ := h.exists_coeffs_of_fibrewise_span hf
  rw [map_sum]
  refine R.W.sum_mem fun j _ => ?_
  rw [Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  exact add_mem (mul_mem (hCoeff4 j) (mul_mem (nat_cast_mem_and_reduce _).1 (mul_mem (hyAux8 _) hdy)))
    (mul_mem (hyAux8 _) (deriv_mem_of_mem_simple_adjoin hxScale d hd (c j).2 (hCoeff4 j)))

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
