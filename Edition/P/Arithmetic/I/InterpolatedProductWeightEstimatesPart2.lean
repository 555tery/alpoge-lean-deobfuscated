/- Reading edition
Bounds Frobenius lifts of individual homogeneous factors and their interpolated products,
then compares the accumulated exponents with the prescribed instance size.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatementsPart2
import P.CoordinateModels.W.WittAdditionPullbackVariables

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace InterpolatedProductWeightBound

section ImportedGeneralCase
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weight_at_most_zero14 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem mem_weight_at_most_of_le20 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem prod_mem_weight_at_most8 {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weightAtMost p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_mem_weight_at_most_zero14 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map_mem_weight_at_most_of_homogeneous {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoordPolynomial K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weightAtMost p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ weightAtMost p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hExponentSumEq : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← hExponentSumEq, Finset.sum_mul]
  exact prod_mem_weight_at_most8 _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_le (hX i) (e i)

omit [Fact p.Prime] in
theorem multiIndexWeight_single (ω : ι → ℝ) (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem frobenius_lift_X_mem_weight_at_most5 (ω : ι → ℝ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p (fun _ : ι => m + 1) K ω (ω l) := by
  have hWeightPos : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), hWeightPos⟩ : CoordIndex (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [wittFrobeniusSubstitution, aeval_X, AdditionPullback.wittVariables_coeff (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) hWeightPos]
    rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (multiIndexWeight_single (p := p) ω _ _).trans ?_
  simp only [coordWeight, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end ImportedGeneralCase

section Approximation3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem frobenius_copy_weight_bound (ω : Constraint r × Fin d → ℝ) {M : ℝ} (h : Fin d → MvPolynomial (Fin 2) K) {δ : ℕ}
    (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (Constraint.denominatorVar, i) ≤ M) (hb : ω (Constraint.numeratorVar, i) ≤ M) :
    wittFrobeniusSubstitution p (constraintDepth d r m) K (evalCopyForm K d r h i) ∈ weightAtMost p (constraintDepth d r m) K ω (δ * M) := by
  refine map_mem_weight_at_most_of_homogeneous
    ((wittFrobeniusSubstitution p (constraintDepth d r m) K).comp (aeval ![X (Constraint.denominatorVar, i), X (Constraint.numeratorVar, i)])) ?_ hh
  intro k
  fin_cases k
  · simpa using mem_weight_at_most_of_le20 ha (frobenius_lift_X_mem_weight_at_most5 (p := p) (K := K) (m := m) ω (Constraint.denominatorVar, i))
  · simpa using mem_weight_at_most_of_le20 hb (frobenius_lift_X_mem_weight_at_most5 (p := p) (K := K) (m := m) ω (Constraint.numeratorVar, i))

theorem frobenius_initial_factor_weight_bound (ω : Constraint r × Fin d → ℝ) {M : ℝ} (baseDegree2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K)
    {δ : ℕ} (i : Fin d) (hh : (h i).IsHomogeneous δ) (ha : ω (Constraint.denominatorVar, i) ≤ M)
    (hb : ω (Constraint.numeratorVar, i) ≤ M) :
    wittFrobeniusSubstitution p (constraintDepth d r m) K (scaledPolynomialCopy K d r baseDegree2 h i) ∈
      weightAtMost p (constraintDepth d r m) K ω (((baseDegree2 : ℝ) + δ) * M) := by
  rw [scaledPolynomialCopy, map_mul, map_pow]
  refine mem_weight_at_most_of_le20 (le_of_eq (by ring)) (mul_mem_weightAtMost (pow_mem_weight_le (mem_weight_at_most_of_le20 ha
    (frobenius_lift_X_mem_weight_at_most5 (p := p) (K := K) (m := m) ω (Constraint.denominatorVar, i))) baseDegree2) (frobenius_copy_weight_bound ω h i hh ha hb))

theorem frobenius_monomial_factor_weight_bound (ω : Constraint r × Fin d → ℝ) {M : ℝ} (baseDegree2 E : ℕ) (δ : Fin d → ℕ) (i : Fin d)
    (ha : ∀ i', ω (Constraint.denominatorVar, i') ≤ M) :
    wittFrobeniusSubstitution p (constraintDepth d r m) K (numeratorPowerProduct K d r baseDegree2 E δ i) ∈
      weightAtMost p (constraintDepth d r m) K ω (((baseDegree2 : ℝ) + δ i) * M + E * (((d : ℝ) - 1) * M)) := by
  rw [numeratorPowerProduct, map_mul, map_pow, map_pow, map_prod]
  have hP := prod_mem_weight_at_most8 (p := p) (Finset.univ.erase i)
    (fun i' => wittFrobeniusSubstitution p (constraintDepth d r m) K (X (Constraint.denominatorVar, i'))) (fun _ => M)
    fun i' _ => mem_weight_at_most_of_le20 (ha i') (frobenius_lift_X_mem_weight_at_most5 (p := p) (K := K) (m := m) ω (Constraint.denominatorVar, i'))
  have hd : 1 ≤ d := Fin.pos i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at hP
  have H := mul_mem_weightAtMost (pow_mem_weight_le (mem_weight_at_most_of_le20 (ha i) (frobenius_lift_X_mem_weight_at_most5 (p := p) (K := K) (m := m) ω (Constraint.denominatorVar, i)))
    (baseDegree2 + δ i)) (pow_mem_weight_le hP E)
  refine mem_weight_at_most_of_le20 (le_of_eq ?_) H
  push_cast
  ring

theorem sum_fin_filter_lt_eq_sum_range3 {j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_const_ge_add_sum_const_lt {j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ =>
    show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
      split_ifs <;> first | omega | simp]
  simp

theorem frobenius_interpolated_weight_bound (ω : Constraint r × Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (baseDegree2 κ : ℕ) (E : ℕ → ℕ)
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (hh : ∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ)
    (ha : ∀ i, ω (Constraint.denominatorVar, i) ≤ M) (hb : ∀ i, ω (Constraint.numeratorVar, i) ≤ M) {j : ℕ} (hj : j ≤ d) :
    wittFrobeniusSubstitution p (constraintDepth d r m) K (stageProduct2 K d r baseDegree2 E h δ j) ∈ weightAtMost p (constraintDepth d r m) K ω
      (((d : ℝ) * ((baseDegree2 : ℝ) + κ) + ((d : ℝ) - 1) * ∑ i ∈ Finset.range j, (E (i + 1) : ℝ)) * M) := by
  have hδ : ∀ i, ((baseDegree2 : ℝ) + δ i) * M ≤ ((baseDegree2 : ℝ) + κ) * M := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (hh i).2 baseDegree2) hM
  rw [stageProduct2, map_mul, map_prod, map_prod]
  have h1 := prod_mem_weight_at_most8 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => wittFrobeniusSubstitution p (constraintDepth d r m) K (scaledPolynomialCopy K d r baseDegree2 h i)) (fun _ => ((baseDegree2 : ℝ) + κ) * M)
    fun i _ => mem_weight_at_most_of_le20 (hδ i) (frobenius_initial_factor_weight_bound ω baseDegree2 h i (hh i).1 (ha i) (hb i))
  have h2 := prod_mem_weight_at_most8 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => wittFrobeniusSubstitution p (constraintDepth d r m) K (numeratorPowerProduct K d r baseDegree2 (E ((i : ℕ) + 1)) δ i))
    (fun i => ((baseDegree2 : ℝ) + κ) * M + (E ((i : ℕ) + 1) : ℝ) * (((d : ℝ) - 1) * M))
    fun i _ => mem_weight_at_most_of_le20 (add_le_add_left (hδ i) _) (frobenius_monomial_factor_weight_bound ω baseDegree2 (E ((i : ℕ) + 1)) δ i ha)
  refine mem_weight_at_most_of_le20 (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_const_ge_add_sum_const_lt,
    sum_fin_filter_lt_eq_sum_range3 hj (fun i => (E (i + 1) : ℝ) * (((d : ℝ) - 1) * M)), ← Finset.sum_mul]
  ring

end Approximation3

theorem interpolated_degree_le_instance_size {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) {j : ℕ} (hj : j + 1 ≤ d) :
    d * (initialNumeratorDegree q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1) ≤
      annihilatingPolynomialDegreeBound d q r s l m κ := by
  set P := (8 * d) ^ d * successorOrderBase q s l m κ with hPEq
  have hPowBound8 : 1 ≤ (8 * d) ^ d := Nat.one_le_pow _ _ (by omega)
  have hK : initialNumeratorDegree q s l m + κ ≤ P := by
    have : initialNumeratorDegree q s l m + κ ≤ successorOrderBase q s l m κ := by unfold successorOrderBase; omega
    exact this.trans (Nat.le_mul_of_pos_left _ hPowBound8)
  have hPointwise : ∀ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1) ≤ P := fun i hi => by
    have hi' : i + 1 ≤ d := by have := Finset.mem_range.1 hi; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi')
  have hS : ∑ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1) ≤ d * P := by
    refine (Finset.sum_le_card_nsmul _ _ _ hPointwise).trans ?_
    rw [Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hj
  have hlast : stageVanishingOrder d q s l m κ (d + 1) = 8 * d * P := by
    simp only [stageVanishingOrder, hPEq, pow_succ]
    ring
  have hqr : 1 ≤ q * r ^ 4 := Nat.mul_le_mul hq (Nat.one_le_pow _ _ (by omega))
  have hPowLe : 100 * d * q * r ^ 4 * stageVanishingOrder d q s l m κ (d + 1) ≤ annihilatingPolynomialDegreeBound d q r s l m κ := by
    unfold annihilatingPolynomialDegreeBound
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hsub : (d - 1) * ∑ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1) ≤ d * (d * P) :=
    Nat.mul_le_mul (Nat.sub_le d 1) hS
  have hdP : d * P + d * (d * P) ≤ 100 * d * q * r ^ 4 * (8 * d * P) := by
    have e1 : d * P ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have e2 : d * (d * P) ≤ d * (8 * d * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e3 : 2 * (d * (8 * d * P)) ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) :=
      Nat.mul_le_mul_right _ (by omega)
    calc d * P + d * (d * P) ≤ 2 * (d * (8 * d * P)) := by omega
      _ ≤ 100 * (q * r ^ 4) * (d * (8 * d * P)) := e3
      _ = 100 * d * q * r ^ 4 * (8 * d * P) := by ring
  rw [hlast] at hPowLe
  calc d * (initialNumeratorDegree q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1)
      ≤ d * P + d * (d * P) := Nat.add_le_add (Nat.mul_le_mul_left _ hK) hsub
    _ ≤ _ := hdP.trans hPowLe

end InterpolatedProductWeightBound

open InterpolatedProductWeightBound in
theorem interpolated_product_weight_bound : InterpolatedProductWeightBound := by
  intro q s l m κ d r hd hq hr p _ K _ h δ hh τ hτ j hj1 hjBound2
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · have H := frobenius_interpolated_weight_bound (p := p) (K := K) (r := r) (m := m) (1 : Constraint r × Fin d → ℝ) zero_le_one
      (initialNumeratorDegree q s l m) κ (stageVanishingOrder d q s l m κ) h δ hh (fun _ => le_rfl) (fun _ => le_rfl) hjBound2
    refine mem_weight_at_most_of_le20 ?_ H
    have hN := interpolated_degree_le_instance_size (s := s) (l := l) (m := m) (κ := κ) hd hq hr (j := j) hjBound2
    have hR : ((d * (initialNumeratorDegree q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), stageVanishingOrder d q s l m κ (i + 1) : ℕ) :
        ℝ) ≤ (annihilatingPolynomialDegreeBound d q r s l m κ : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub hd] at hR
    linarith
  · have hM : 0 ≤ binaryWeightBound q r τ := (hτ _).trans (le_max_left _ _)
    have H := frobenius_interpolated_weight_bound (p := p) (K := K) (d := d) (r := r) (m := m) (fun x => τ x.1) hM
      (initialNumeratorDegree q s l m) κ (stageVanishingOrder d q s l m κ) h δ hh (fun _ => le_max_left _ _)
      (fun _ => (le_max_left _ _).trans (le_max_right _ _)) hjBound2
    refine mem_weight_at_most_of_le20 (le_of_eq ?_) H
    simp only [stageThreshold]

end ArithmeticCore.Gadget.MonicPolynomialData
