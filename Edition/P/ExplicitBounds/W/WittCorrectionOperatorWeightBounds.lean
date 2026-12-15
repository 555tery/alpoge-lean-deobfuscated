/- Reading edition
Shows that the correction operator commutes with multiplication by left polynomials,
computes its value on one, and bounds its increase in weight.
-/

import P.ExplicitBounds.W.WittGeometricFactorWeightEstimates
import P.ExplicitBounds.W.WittCoordinateRenaming

open scoped BigOperators
noncomputable section

namespace ArithBounds.WittRegularity

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem ev_monomial_eq_zero_of_inl_mem_support {I : WittMultiIndex fun _ : α ⊕ β => n}
    {v : CoordIndex fun _ : α ⊕ β => n} (hWitness : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (denominatorCorrection p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hWitness ?_
  rw [ha]
  simp [denominatorCorrection, Finsupp.mem_support_iff.1 hWitness]

omit [CharP K p] in
private theorem deriv_map_inl_eq_zero_of_inr_mem_support (N : Construction6.TruncWittPoly K n α) {J : WittMultiIndex fun _ : α ⊕ β => n}
    {v : CoordIndex fun _ : α ⊕ β => n} (hWitness : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (Construction6.renameWittVariables p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : Construction6.renameWittVariables p K n .inl N ∈ weightAtMost p _ K ω 0 := by
    rw [witt_reindex_eq_rename]
    exact rename_mem_weightAtMost2 p K Sum.inl_injective ω 0
      (mem_weightAtMost_iff.2 fun a _ => by simp [ω, indexWeight, Finsupp.weight_apply])
  have hWeightPos : 0 < indexWeight p ω J := by
    rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (coord_weight_pos u).le)) ⟨v, hWitness, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness))
      (by simpa [ω] using coord_weight_pos v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe J hN) a ha, indexWeight_nonneg (p := p) hω a]

theorem correction_mul_left_polynomial (t : ℕ) (N : Construction6.TruncWittPoly K n α) (A :
    Construction6.TruncWittPoly K n (α ⊕ β)) :
    clearedTaylorOperator p K n den num t (Construction6.renameWittVariables p K n .inl N * A) =
      Construction6.renameWittVariables p K n .inl N * clearedTaylorOperator p K n den num t A := by
  classical
  rw [clearedTaylorOperator_apply, clearedTaylorOperator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, hWitness, a, ha⟩ := hI
    simp [ev_monomial_eq_zero_of_inl_mem_support den num hWitness ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, diff_mul, Finset.sum_eq_single (0, I), D_zero, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq hSupportMem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, hWitness⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have hVSupport : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at hWitness ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v hVSupport a)
    · rw [deriv_map_inl_eq_zero_of_inr_mem_support N hWitness h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem correction_one_eq_den_pow {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    clearedTaylorOperator p K n den num t 1 = Construction6.denominatorPower p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [clearedTaylorOperator_apply, Finset.sum_eq_single 0]
  · simp only [D_zero, Module.End.one_apply, natIndexWeight, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, Construction6.denominatorPower, denominatorWittVector, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [diff_eq_coeff_addition_pullback, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (mem_indicesWeightBelow_iff2.2 (by rw [index_weight_zero2]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem ev_monomial_mem_weightAtMost2 {ι κ : Type} {τ : ι → ℝ} (z : CoordinateFamily p κ (Construction6.TruncWittPoly K n
    ι)) (a : ℝ)
    (hz : ∀ v : CoordIndex fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ weightAtMost p _ K τ (a * coordWeight p v))
    (I : WittMultiIndex fun _ : κ => n) : ev K _ z (monomial I 1) ∈ weightAtMost p _ K τ (a * indexWeight p 1 I) := by
  classical
  have key (s : Finset (CoordIndex fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      weightAtMost p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * coordWeight p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using one_mem_weight_at_most (p := p) (K := K) (ω := τ) le_rfl
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_weightAtMost (pow_mem_weight_le (hz v) _) ih
  have e : a * indexWeight p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * coordWeight p v) := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem correction_direction_coeff_weight_le {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : CoordIndex fun _ : α ⊕ β => n) :
    (denominatorCorrection p K n den num v.1.1).coeff v.1.2 ∈ weightAtMost p _ K τ (t₀ * (n * c + 1) * coordWeight p v) := by
  have hWitness : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [denominatorCorrection]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n τ u) ((c : ℤ) + 1) (n - 1)
      (Construction6.clearedFractionVector p K n den num l) := by
    intro j hj
    have hb := relation_coeff_weight_le (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [mem_weight_filtration_iff]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : WittAuxiliary.HasWittDegreeBound (scaledWeightFiltration3 p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-teichmullerGeometricFactor n (denominatorWittVector p K n (β := β) den)) := by
    intro j hj
    have hb := neg_geometric_factor_coeff_weight_le
      (fun j hj => denominator_coeff_weight_le (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [mem_weight_filtration_iff]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := WittAuxiliary.HasWittDegreeBound.mul hrel hinv v.1.2 (by omega)
  rw [mem_weight_filtration_iff] at hb
  simp only [denominatorCorrection, Sum.elim_inr]
  convert hb using 2
  simp only [u, coordWeight]
  push_cast
  ring

theorem correction_weight_le {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : Construction6.TruncWittPoly K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ weightAtMost p _ K τ γ) :
    clearedTaylorOperator p K n den num t A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [clearedTaylorOperator_apply]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := mem_indicesWeightBelow_iff2.1 hI
  have hL := nat_weight_le_of_index_weight_le hn hd.le
  have hDenPowWeight := pow_mem_weight_le (denominator_coeff_weight_le den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - natIndexWeight p I))
  have hFractionEstimate := ev_monomial_mem_weightAtMost2 (denominatorCorrection p K n den num) (t₀ * (n * c + 1))
    (correction_direction_coeff_weight_le den num hden hnum ht₀ hτ) I
  refine weight_at_most_mono6 ?_ (mul_mem_weightAtMost (deriv_mem_weightedDegLe I hA)
      (mul_mem_weightAtMost hDenPowWeight hFractionEstimate))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have hIndexEstimate := index_weight_eq_nat_weight_mul_scale (p := p) I
  have he : ((n * (p ^ (n - 1) * t - natIndexWeight p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - indexWeight p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, hIndexEstimate]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * indexWeight p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := indexWeight_nonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end ArithBounds.WittRegularity
