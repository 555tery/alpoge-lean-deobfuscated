/- Reading edition
Establishes base change, degree bounds and a Bézout identity for derivative resultants,
then uses their nonvanishing and unit values to study plane model reduction.
-/

module
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
public import P.Arithmetic.B.BivariateDegreeAndHomogenization

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} {G : R[X][Y]}

theorem derivative_resultant_map (n : ℕ) (G : R[X][Y]) (f : R →+* S) :
    derivativeResultant2 n (G.map (mapRingHom f)) = (derivativeResultant2 n G).map f := by
  rw [derivativeResultant2, derivativeResultant2, derivative_map, resultant_map_map, coe_mapRingHom]

theorem derivative_resultant_nat_degree_le (hG : ∀ j, (G.coeff j).natDegree ≤ n) :
    (derivativeResultant2 n G).natDegree ≤ 2 * n ^ 2 := by
  have hM : ∀ i j, (sylvester G (derivative G) n (n - 1) i j).natDegree ≤ n := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [coeff_derivative, ← Nat.cast_succ]
        exact natDegree_mul_le.trans (by simpa using hG _)
      · simp
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hG _
      · simp
  rw [derivativeResultant2, resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R[X], smul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ n fun i _ => hM _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc (n + (n - 1)) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
    _ = 2 * n ^ 2 := by ring

theorem derivative_resultant_bezout2 (hn : 0 < n) (hG : G.natDegree ≤ n) :
    ∃ U V : R[X][Y], G * U + derivative G * V = C (derivativeResultant2 n G) := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) hG
    ((natDegree_derivative_le G).trans (Nat.sub_le_sub_right hG 1)) (Or.inl hn.ne')
  exact ⟨p, q, h⟩

end

theorem pad_monic_spec {F : Type} [Field F] {r : ℕ} {N : F[X]} (hN : N ≠ 0) (hr : N.natDegree ≤ r) :
    (padMonic r N).Monic ∧ (padMonic r N).natDegree = r ∧ N ∣ padMonic r N := by
  have hm : (N * C N.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hN
  have hd : (N * C N.leadingCoeff⁻¹).natDegree = N.natDegree :=
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hN))
  unfold padMonic
  refine ⟨(monic_X_pow _).mul hm, ?_, dvd_mul_of_dvd_right (dvd_mul_right _ _) _⟩
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, hd]
  omega

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem IsPlaneModel.derivative_resultant_ne_zero2 (h : IsPlaneModel x y G) (hx : IsSeparatingElement k x) :
    derivativeResultant2 G.natDegree G ≠ 0 := by
  have hMin2 := h.minpoly_eq_map_aeval
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' : aeval x p = 0 := by
      rw [← AdjoinSimple.algebraMap_gen k x, aeval_algebraMap_apply]
      simpa using congrArg (algebraMap k⟮x⟯ L) hp
    exact (injective_iff_map_eq_zero _).1 (transcendental_iff_injective.1 h.transcendental) p hp'
  generalize (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom = φ at hMin2 hinj
  have hfm : (G.map φ).Monic := h.monic.map φ
  have hdeg : (G.map φ).natDegree = G.natDegree := h.monic.natDegree_map φ
  have hsep : IsCoprime (G.map φ) (derivative (G.map φ)) := by
    rw [← hMin2]
    have := hx.2
    exact Algebra.IsSeparable.isSeparable k⟮x⟯ y
  intro h0
  have hres : resultant (G.map φ) (derivative (G.map φ)) G.natDegree (G.natDegree - 1) = 0 := by
    rw [derivative_map, resultant_map_map, ← derivativeResultant2, h0, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, G.natDegree - 1 = (derivative (G.map φ)).natDegree + j :=
    ⟨_, (Nat.add_sub_cancel' (hdeg ▸ natDegree_derivative_le (G.map φ))).symm⟩
  have hc : (G.map φ).coeff G.natDegree = 1 := by rw [← hdeg]; exact hfm.coeff_natDegree
  rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, hc, one_pow, one_mul] at hres
  exact resultant_ne_zero _ _ hsep (by rwa [hdeg])

theorem IsPlaneModel.good_reduction_of_resultant_unit (h : IsPlaneModel x y G) {P : Place2 k L} (hx : P.1 x ≤ 1)
    (hN : P.1 (aeval x (derivativeResultant2 G.natDegree G)) = 1) : IsRegularChartAt x y G P := by
  obtain ⟨U, V, hUV⟩ := derivative_resultant_bezout2 (G := G) h.nat_degree_pos le_rfl
  have hy := valuation_root_le_one_of_monic P h.monic h.aeval_eq_zero hx
  have hUV' := congrArg (aevalAeval x y) hUV
  rw [map_add, map_mul, map_mul, h.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hUV'
  refine ⟨hx, le_antisymm (valuation_aevalAeval_le_one P hx hy _) ?_⟩
  calc 1 = P.1 (aevalAeval x y (derivative G)) * P.1 (aevalAeval x y V) := by
        rw [← map_mul, hUV', hN]
    _ ≤ P.1 (aevalAeval x y (derivative G)) :=
        mul_le_of_le_one_right' (valuation_aevalAeval_le_one P hx hy V)

end ArithmeticCore.FrobeniusProjectiveFiltration
