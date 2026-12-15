/- Reading edition
Defines degree and coefficient bounds with controlled denominators, proves monotonicity of
height and gap estimates, and supplies a common denominator for integral evaluations.
-/

module
public import P.Consequences.P.PolynomialAbcReductionsAndConsequences
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def IntegralPolynomialSize (P : ℚ[X]) (e H : ℕ) : Prop :=
  P.natDegree ≤ e ∧ ∀ i, ∃ z : ℤ, |z| ≤ (H : ℤ) ∧ (z : ℚ) = P.coeff i

def RationalPolynomialSize (P : ℚ[X]) (e H : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ H ∧ IntegralPolynomialSize (Polynomial.C (m : ℚ) * P) e H

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

theorem IntegralPolynomialSize.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : IntegralPolynomialSize P e H) (he : e ≤ e') (hH : H ≤ H') :
    IntegralPolynomialSize P e' H' := by
  refine ⟨h.1.trans he, fun i => ?_⟩
  obtain ⟨z, hz, hq⟩ := h.2 i
  exact ⟨z, hz.trans (by exact_mod_cast hH), hq⟩

theorem RationalPolynomialSize.mono {P : ℚ[X]} {e e' H H' : ℕ} (h : RationalPolynomialSize P e H) (he : e ≤ e') (hH : H ≤ H') :
    RationalPolynomialSize P e' H' := by
  obtain ⟨m, hm0, hHAux10, hz⟩ := h
  exact ⟨m, hm0, hHAux10.trans hH, hz.mono he hH⟩

theorem IntegralPolynomialSize.to_rational_polynomial_size {P : ℚ[X]} {e H : ℕ} (h : IntegralPolynomialSize P e H)
    (hH : 1 ≤ H) : RationalPolynomialSize P e H :=
  ⟨1, one_pos, hH, by simpa using h⟩

theorem integral_size_of_int_polynomial (f : ℤ[X]) {H : ℕ} (h : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    IntegralPolynomialSize (f.map (Int.castRingHom ℚ)) f.natDegree H :=
  ⟨natDegree_map_le, fun i => ⟨f.coeff i, h i, by simp⟩⟩

theorem abc_height_at_mono_delta {F : Type} [Field F] [NumberField F] {δ δ' B : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ δ')
    (h : AbcHeightAt F δ B) : AbcHeightAt F δ' B := by
  intro y hy0 hy1
  have hy := h y hy0 hy1
  have hn : 0 ≤ logarithmicRadical2 y + B := by
    by_contra hneg
    have : (1 + δ) * (logarithmicRadical2 y + B) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith [ht_nonneg y]
  exact hy.trans (mul_le_mul_of_nonneg_right (by linarith) hn)

theorem gap_principle_at_mono_constant {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (hC : C ≤ C')
    (h : PolynomialHeightBound2 F f ε C) : PolynomialHeightBound2 F f ε C' :=
  fun x hx => (h x hx).trans (by linarith)

theorem gap_principle_at_mono_epsilon {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε ε' C : ℝ} (hε : ε ≤ ε')
    (h : PolynomialHeightBound2 F f ε C) : PolynomialHeightBound2 F f ε' C := by
  intro x hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (ht_nonneg x)).trans (h x hx)

theorem nonrational_root_count_le_natDegree {f : ℚ[X]} (hf : f.Separable) :
    nonrationalRootCount f ≤ f.natDegree := by
  classical
  have hP0 : f.map (algebraMap ℚ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 hf.ne_zero
  have hLevelSet : {z : ℂ | aeval z f = 0} = ↑(f.map (algebraMap ℚ ℂ)).roots.toFinset := by
    ext z
    simp [mem_roots hP0, eval_map_algebraMap]
  have hcard : {z : ℂ | aeval z f = 0}.ncard = f.natDegree := by
    rw [hLevelSet, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hf.map),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]
  rw [nonrationalRootCount, ← hcard]
  exact Set.ncard_le_ncard (fun z hz => hz.1) (hLevelSet ▸ Finset.finite_toSet _)

theorem RationalPolynomialSize.exists_common_eval_denominator {P : ℚ[X]} {e H : ℕ} (h : RationalPolynomialSize P e H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x P) ≤ 1 := by
  obtain ⟨m, hm0, hHAux10, hdeg, hcoeff⟩ := h
  refine ⟨m, hm0, hHAux10, fun F _ _ x v hm hx => ?_⟩
  have hvm : v.valuation F (m : F) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F), v.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hm
  have hint : aeval x (Polynomial.C (m : ℚ) * P) ∈ (v.valuation F).integer := by
    rw [aeval_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => ?_
    obtain ⟨z, -, hz⟩ := hcoeff i
    rw [← hz, algebra_compatible_smul F, map_intCast, smul_eq_mul]
    refine Subring.mul_mem _ ?_ (Subring.pow_mem _ hx _)
    rw [Valuation.mem_integer_iff, ← map_intCast (algebraMap (𝓞 F) F)]
    exact v.valuation_le_one _
  rw [Valuation.mem_integer_iff, map_mul, aeval_C, map_natCast, map_mul, hvm, one_mul] at hint
  exact hint

end ArithmeticResults
