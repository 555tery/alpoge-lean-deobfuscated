/- Reading edition
Proves that coefficients of a polynomial evaluated at shifted Witt variables lie in a
bounded filtered span, using a weight grading map, weighted homogeneity of sums of Witt
variables and a sum splitting equivalence.
-/

import P.Arithmetic.P.PerturbedWittEvaluationReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)

section PrimeCharSection
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def powerWeight (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) a

private def weightGradingEmbedding (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    CoordPolynomial K dep →ₐ[K] Polynomial (CoordPolynomial K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def sumWittVariables (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    CoordinateFamily p ν (CoordPolynomial K fun _ : ν ⊕ ν => m + 1) :=
  fun i => wittVariables p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + wittVariables p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def splitVariables5 (m : ℕ) (K σ ν : Type) [Field K] :
    (CoordPolynomial K fun _ : ν ⊕ ν => m + 1) →ₐ[K] CoordPolynomial (CoordPolynomial K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem indexWeight_mul_pow5 [Fact p.Prime] {κ : Type} (a : WittMultiIndex fun _ : κ => m + 1) :
    indexWeight p 1 a * (p : ℝ) ^ m = powerWeight p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_apply, powerWeight, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hWitness : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem weight_bounds_of_mem_filtered {κ : Type} {t k : ℕ} {M : CoordPolynomial K fun _ : κ => m + 1}
    (hM : M ∈ weightAtLeast p (fun _ : κ => m + 1) K 1 t ⊓ weightAtMost p (fun _ : κ => m + 1) K 1 k)
    {a : WittMultiIndex fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ powerWeight p _ a ∧ powerWeight p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ indexWeight p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : indexWeight p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := indexWeight_mul_pow5 (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem monomial_mem_filtered_of_weight_bounds {κ : Type} {k : ℕ} {a : WittMultiIndex fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ powerWeight p _ a) (h2 : powerWeight p _ a ≤ k * p ^ m) :
    monomial a c ∈ weightAtLeast p (fun _ : κ => m + 1) K 1 1 ⊓ weightAtMost p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := indexWeight_mul_pow5 (p := p) a
  have hScaleLe : (1 : ℝ) * (p : ℝ) ^ m ≤ indexWeight p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : indexWeight p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right hScaleLe hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem weightGrading_monomial2 {κ : Type} {dep : κ → ℕ} (b : WittMultiIndex dep) (c : K) :
    weightGradingEmbedding p K dep (monomial b c) =
      Polynomial.monomial (powerWeight p dep b) (monomial b c) := by
  classical
  rw [weightGradingEmbedding, aeval_monomial, monomial_eq, powerWeight, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem weightGrading_coeff_coeff {κ : Type} {dep : κ → ℕ} (P : CoordPolynomial K dep) (e : ℕ)
    (a : WittMultiIndex dep) :
    ((weightGradingEmbedding p K dep P).coeff e).coeff a = if powerWeight p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [weightGrading_monomial2, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : powerWeight p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem weightGrading_wittVariable {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (weightGradingEmbedding p K dep).toRingHom (wittVariables p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (wittVariables p dep K l) := by
  ext n
  rw [WittAuxiliary.teichmuller_mul_coeff2, WittVector.map_coeff, WittVector.map_coeff]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, weightGradingEmbedding]
    erw [aeval_X]
  · simp

private theorem wittVariable_add_coeff_isWeightedHomogeneous {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : CoordIndex dep => p ^ v.1.2)
      ((wittVariables p dep K l + wittVariables p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : weightGradingEmbedding p K dep ((wittVariables p dep K l + wittVariables p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((wittVariables p dep K l + wittVariables p dep K l').coeff j) := by
    have h := WittVector.map_coeff (weightGradingEmbedding p K dep).toRingHom (wittVariables p dep K l + wittVariables p dep K l') j
    rw [map_add, weightGrading_wittVariable, weightGrading_wittVariable, ← mul_add, ← map_add,
      WittAuxiliary.teichmuller_mul_coeff2, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := weightGrading_coeff_coeff (p := p) ((wittVariables p dep K l + wittVariables p dep K l').coeff j)
    (powerWeight p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra hNonzero
  rw [if_neg fun h' => hNonzero (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem eval_genericPoint_monomial_isWeightedHomogeneous {ν : Type} (a : WittMultiIndex fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : CoordIndex fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (sumWittVariables p m K ν) (monomial a c)) (powerWeight p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, powerWeight, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (wittVariable_add_coeff_isWeightedHomogeneous _ _ _ _).pow _

private theorem exists_support_weight_eq_of_eval {ν : Type} {M : JetCoeffIndex K (m + 1) ν}
    {b : WittMultiIndex fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (sumWittVariables p m K ν) M).support) :
    ∃ a ∈ M.support, powerWeight p _ b = powerWeight p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, eval_genericPoint_monomial_isWeightedHomogeneous a _ hNonzero⟩

private theorem complementSumEquiv_monomial_one {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : WittMultiIndex fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (a : WittMultiIndex fun _ : ν => m + 1),
      splitVariables5 m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      powerWeight p _ b = powerWeight p _ a + ∑ i, slotDegree p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [powerWeight, slotDegree]⟩ ?_
  rintro ⟨⟨i | i, j⟩, hWitness⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), hWitness⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, splitVariables5]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [powerWeight, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), hWitness⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, splitVariables5]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [powerWeight, slotDegree, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : CoordIndex (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), hWitness⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem complementSumEquiv_monomial {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : WittMultiIndex fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (a : WittMultiIndex fun _ : ν => m + 1),
      splitVariables5 m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      powerWeight p _ b = powerWeight p _ a + ∑ i, slotDegree p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := complementSumEquiv_monomial_one (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : CoordPolynomial K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem complementSum_coeff_mem_filtered {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : JetCoeffIndex K (m + 1) ν}
    (hM : M ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 t ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k)
    (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, slotDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (splitVariables5 m K σ ν (ev K _ (sumWittVariables p m K ν) M)).coeff I ∈
      weightAtLeast p (fun _ : ν => m + 1) K 1 1 ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (sumWittVariables p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := complementSumEquiv_monomial (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with hConeMeasurable
  · subst hConeMeasurable
    obtain ⟨a', ha', hwa⟩ := exists_support_weight_eq_of_eval (p := p) hb
    obtain ⟨h1, h2⟩ := weight_bounds_of_mem_filtered hM ha'
    have e1 : powerWeight p _ a + ∑ i, slotDegree p I' (Sum.inr i) = powerWeight p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, slotDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomial_mem_filtered_of_weight_bounds _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem coeff_add_congr {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have hTruncEq : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, hTruncEq])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end PrimeCharSection

theorem shifted_coeff_filtered_span_bound : ShiftedCoeffFilteredSpanBound := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (CoordPolynomial K fun _ : ν ⊕ ν => m + 1) →ₐ[K] CoordPolynomial S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (splitVariables5 m K σ ν) with hχ
  have hCoeffMap : ∀ v : CoordIndex fun _ : ν => m + 1,
      χ ((sumWittVariables p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((sumWittVariables p m K ν i).coeff j) =
      (WittVector.map C (r i) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((sumWittVariables p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (sumWittVariables p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, sumWittVariables, map_add]
    refine coeff_add_congr j (fun j' hLt16 => ?_) (fun j' hLt16 => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [wittVariables, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, splitVariables5]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [wittVariables, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, splitVariables5]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (sumWittVariables p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext hCoeffMap]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (complementSum_coeff_mem_filtered hM I hI)

end ArithmeticCore.FixedDegree2
