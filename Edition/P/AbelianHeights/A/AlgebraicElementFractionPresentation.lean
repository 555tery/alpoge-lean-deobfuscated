/- Reading edition
Builds the subfield of elements whose nonzero multiples lie in A[w] for algebraic w, and
uses pseudodivision by a minimal polynomial to give controlled presentations of elements
of the generated field.
-/

module
public import P.AbelianHeights.P.PrimitiveElementChartCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

variable {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]

private def adjoinWithDenominators (hinj : Function.Injective (algebraMap A L)) (w : L)
    (hw : IsAlgebraic A w) : Subfield L where
  carrier := {x | ∃ q : A, q ≠ 0 ∧ algebraMap A L q * x ∈ Algebra.adjoin A {w}}
  mul_mem' := by
    rintro x y ⟨q, hq, hx⟩ ⟨r, hr, hy⟩
    refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
    convert Subalgebra.mul_mem _ hx hy using 1
    rw [map_mul]
    ring
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨q, hq, hx⟩ ⟨r, hr, hy⟩
    refine ⟨q * r, mul_ne_zero hq hr, ?_⟩
    convert Subalgebra.add_mem _ (Subalgebra.smul_mem _ hx r) (Subalgebra.smul_mem _ hy q)
      using 1
    simp only [Algebra.smul_def, map_mul]
    ring
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨q, hq, hx⟩
    exact ⟨q, hq, by simpa using Subalgebra.neg_mem _ hx⟩
  inv_mem' := by
    rintro x ⟨q, hq, hx⟩
    by_cases hx0 : x = 0
    · exact ⟨1, one_ne_zero, by simp [hx0]⟩
    have hq' : algebraMap A L q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq
    have hy0 : algebraMap A L q * x ≠ 0 := mul_ne_zero hq' hx0
    have halg : IsAlgebraic A (algebraMap A L q * x) :=
      Algebra.isAlgebraic_adjoin_singleton_iff.mpr hw _ hx
    obtain ⟨t, ht, r, hr, hDenom2⟩ :=
      halg.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hy0)
    refine ⟨r, hr, ?_⟩
    have heq : algebraMap A L r * x⁻¹ = algebraMap A L q * t := by
      rw [← hDenom2]
      field_simp
    rw [heq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q)
      (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) ht)

private theorem mem_fractionSubfield_iff {hinj : Function.Injective (algebraMap A L)} {w : L}
    {hw : IsAlgebraic A w} {x : L} :
    x ∈ adjoinWithDenominators hinj w hw ↔
      ∃ q : A, q ≠ 0 ∧ ∃ p : A[X], algebraMap A L q * x = aeval w p := by
  change (∃ q : A, q ≠ 0 ∧ algebraMap A L q * x ∈ Algebra.adjoin A {w}) ↔ _
  simp only [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range, eq_comm]

private theorem closure_le_fractionSubfield (hinj : Function.Injective (algebraMap A L)) (w : L)
    (hw : IsAlgebraic A w) :
    Subfield.closure (Set.range (algebraMap A L) ∪ {w}) ≤ adjoinWithDenominators hinj w hw := by
  rw [Subfield.closure_le]
  rintro x (⟨a, rfl⟩ | rfl)
  · exact mem_fractionSubfield_iff.mpr ⟨1, one_ne_zero, C a, by simp⟩
  · exact mem_fractionSubfield_iff.mpr ⟨1, one_ne_zero, X, by simp⟩

private theorem leadingCoeff_pow_mul_dvd {g : A[X]} {w : L} (hpos : 0 < g.natDegree)
    (hBelowFind : ∀ r : A[X], aeval w r = 0 → r.natDegree < g.natDegree → r = 0)
    (hgRoot2 : aeval w g = 0) (f : A[X]) (hf : aeval w f = 0) :
    ∃ (n : ℕ) (Q : A[X]), C (g.leadingCoeff ^ n) * f = Q * g := by
  induction hd : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ m ih =>
  by_cases hlt : m < g.natDegree
  · exact ⟨0, 0, by simp [hBelowFind f hf (hd ▸ hlt)]⟩
  rw [not_lt] at hlt
  by_cases hfZero3 : f = 0
  · exact ⟨0, 0, by simp [hfZero3]⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hpos
  have hLeadG : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hLeadF : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfZero3
  set e := m - g.natDegree
  have hp0 : C g.leadingCoeff * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr hLeadG) hfZero3
  have hm0 : C f.leadingCoeff * X ^ e ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hLeadF) (pow_ne_zero _ X_ne_zero)
  have hqPos2 : C f.leadingCoeff * X ^ e * g ≠ 0 := mul_ne_zero hm0 hg0
  have hpd : (C g.leadingCoeff * f).natDegree = m := by
    rw [natDegree_C_mul hLeadG, hd]
  have hqBound : (C f.leadingCoeff * X ^ e * g).natDegree = m := by
    rw [natDegree_mul hm0 hg0, natDegree_C_mul_X_pow _ _ hLeadF]
    omega
  have hdeg : (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g).degree <
      (C g.leadingCoeff * f).degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hp0, degree_eq_natDegree hqPos2, hpd, hqBound]
    · exact hp0
    · simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow]
      ring
  have hlt' : (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g).natDegree < m := by
    by_cases h0 : C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g = 0
    · rw [h0, natDegree_zero]
      omega
    · rw [← hpd]
      exact natDegree_lt_natDegree h0 hdeg
  have hw' : aeval w (C g.leadingCoeff * f - C f.leadingCoeff * X ^ e * g) = 0 := by
    simp [hf, hgRoot2]
  obtain ⟨n, Q, hQ⟩ := ih _ hlt' _ hw' rfl
  refine ⟨n + 1, Q + C (g.leadingCoeff ^ n * f.leadingCoeff) * X ^ e, ?_⟩
  simp only [C_mul, C_pow] at hQ ⊢
  linear_combination hQ

theorem adjoin_root_presentation : AlgebraicGeneratorPolynomialData := by
  intro A L _ _ _ _ _ hinj w hw k z hz
  classical
  have hex : ∃ d : ℕ, ∃ g : A[X], g ≠ 0 ∧ aeval w g = 0 ∧ g.natDegree = d := by
    obtain ⟨g, hg0, hg⟩ := hw
    exact ⟨_, g, hg0, hg, rfl⟩
  obtain ⟨g, hg0, hgRoot2, hgd⟩ := Nat.find_spec hex
  have hBelowFind : ∀ r : A[X], aeval w r = 0 → r.natDegree < g.natDegree → r = 0 := by
    intro r hr hlt
    by_contra hr0
    exact Nat.find_min hex (hgd ▸ hlt) ⟨r, hr0, hr, rfl⟩
  have hpos : 0 < g.natDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
    rw [aeval_C, map_eq_zero_iff _ hinj] at hgRoot2
    exact hg0 (by rw [hgRoot2, C_0])
  have hDerivative : derivative g ≠ 0 := by
    intro h0
    exact hpos.ne' (derivative_eq_zero.mp h0)
  have hDerivEvalNe : aeval w (derivative g) ≠ 0 := fun h0 =>
    hDerivative (hBelowFind _ h0 (natDegree_derivative_lt hpos.ne'))
  have hCoeffMem18 : aeval w (derivative g) ∈ adjoinWithDenominators hinj w hw :=
    mem_fractionSubfield_iff.mpr ⟨1, one_ne_zero, derivative g, by simp⟩
  obtain ⟨q', hq', h₀, hh₀⟩ := mem_fractionSubfield_iff.mp (Subfield.inv_mem _ hCoeffMem18)
  have hEvalZero : aeval w (C q' - h₀ * derivative g) = 0 := by
    rw [map_sub, map_mul, aeval_C, ← hh₀, mul_assoc, inv_mul_cancel₀ hDerivEvalNe, mul_one, sub_self]
  obtain ⟨n, Q, hQ⟩ := leadingCoeff_pow_mul_dvd hpos hBelowFind hgRoot2 _ hEvalZero
  have hzAux6 : ∀ i, ∃ q : A, q ≠ 0 ∧ ∃ p : A[X], algebraMap A L q * z i = aeval w p := fun i =>
    mem_fractionSubfield_iff.mp (closure_le_fractionSubfield hinj w hw (hz i))
  choose q hq p hp using hzAux6
  refine ⟨g, hpos, hgRoot2, hBelowFind, ∏ i, q i,
    fun i => C (∏ j ∈ Finset.univ.erase i, q j) * p i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hq i, fun i => ?_,
    g.leadingCoeff ^ n * q', Q, C (g.leadingCoeff ^ n) * h₀,
    mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hg0)) hq', ?_⟩
  · rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i), map_mul, map_mul, aeval_C,
      ← hp i]
    ring
  · simp only [C_mul, C_pow] at hQ ⊢
    linear_combination -hQ

end ArithmeticCore.AbelianHeights2
