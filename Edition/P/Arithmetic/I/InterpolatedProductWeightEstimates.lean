/- Reading edition
Bounds the Frobenius lift of each interpolated product by adding the weights of its
homogeneous polynomial copies and its monomial factors.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements
import P.Arithmetic.H.HeightEliminationNumericalBounds
import P.CoordinateModels.W.WittAdditionPullbackVariables

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weightAtMost_zero3 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem mem_weightAtMost_mono3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem prod_mem_weightAtMost_sum2 {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weightAtMost p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_mem_weightAtMost_zero3 (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self a s)) (ih fun i polynomialCopy =>
        h i (Finset.mem_insert_of_mem polynomialCopy))

theorem map_homogeneous_mem_weightAtMost {σ : Type} (φ : MvPolynomial σ K →ₐ[K] CoordPolynomial K dep) {ω : ι → ℝ} {M : ℝ}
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
  exact prod_mem_weightAtMost_sum2 _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_weight_le (hX i) (e i)

omit [Fact p.Prime] in
theorem index_weight_single2 (ω : ι → ℝ) (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem frobenius_X_mem_own_weight (ω : ι → ℝ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p (fun _ : ι => m + 1) K ω (ω l) := by
  have hWeightPos : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), hWeightPos⟩ : CoordIndex (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [wittFrobeniusSubstitution, aeval_X, AdditionPullback.wittVariables_coeff (p := p) (K := K) (dep :=
        fun _ : ι => m + 1) (l := l) hWeightPos]
    rfl
  rw [e]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (index_weight_single2 (p := p) ω _ _).trans ?_
  simp only [coordWeight, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem polynomial_copy_lift_weight_bound (ω : AuxVar2 r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ :
    ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (AuxVar2.a, i) ≤ M) (hc : ω (AuxVar2.c, i) ≤ M) :
    wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (polynomialCopy K d r h i) ∈ weightAtMost p
        (copiedAuxVarDepth d r m) K ω (δ * M) := by
  refine map_homogeneous_mem_weightAtMost ((wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K).comp
      (aeval ![X (AuxVar2.a, i), X (AuxVar2.c, i) - X (AuxVar2.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using mem_weightAtMost_mono3 ha (frobenius_X_mem_own_weight (p := p) (K := K) (m := m) ω (AuxVar2.a, i))
  · simpa using Submodule.sub_mem _ (mem_weightAtMost_mono3 hc (frobenius_X_mem_own_weight (p := p) (K := K) (m := m) ω (AuxVar2.c, i)))
      (mem_weightAtMost_mono3 ha (frobenius_X_mem_own_weight (p := p) (K := K) (m := m) ω (AuxVar2.a, i)))

theorem monomial_factor_lift_weight_bound (ω : AuxVar2 r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (auxiliaryMonomial K d r κ δ i) ∈ weightAtMost p (copiedAuxVarDepth d r m) K ω
      (δ * ω (AuxVar2.c, i) + (interpolationExponent d κ i : ℝ) * (ω (AuxVar2.m, i) + ∑ i' ∈ Finset.univ.erase i,
          ω (AuxVar2.c, i'))) := by
  simp only [auxiliaryMonomial, map_mul, map_pow, map_prod]
  have hP := prod_mem_weightAtMost_sum2 (p := p) (Finset.univ.erase i) (fun i' =>
      wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (X (AuxVar2.c, i')))
    (fun i' => ω (AuxVar2.c, i')) fun i' _ => frobenius_X_mem_own_weight (p := p) (K := K) (m := m) ω (AuxVar2.c, i')
  have := mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le (frobenius_X_mem_own_weight (p :=
      p) (K := K) (m := m) ω (AuxVar2.c, i)) δ)
    (pow_mem_weight_le (frobenius_X_mem_own_weight (p := p) (K := K) (m := m) ω (AuxVar2.m,
        i)) (interpolationExponent d κ i))) (pow_mem_weight_le hP (interpolationExponent d κ i))
  convert this using 2
  ring

theorem sum_fin_filter_lt_eq_sum_range {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_const_erase_fin {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem sum_const_fin_partition {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem interpolated_product_lift_weight_le (ω : AuxVar2 r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (AuxVar2.a, i) ≤ M) (hc : ∀ i, ω (AuxVar2.c, i) ≤ M)
    (hE : ∀ i, ω (AuxVar2.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (AuxVar2.c, i') ≤ E) (j : ℕ) :
    wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (stageProduct2 K d r h κ δ j) ∈ weightAtMost p (copiedAuxVarDepth d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (interpolationExponent d κ i : ℝ)) := by
  rw [stageProduct2, map_mul, map_prod, map_prod]
  have h1 := prod_mem_weightAtMost_sum2 (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (polynomialCopy K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => polynomial_copy_lift_weight_bound ω h hh i (ha i) (hc i)
  have h2 := prod_mem_weightAtMost_sum2 (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => wittFrobeniusSubstitution p (copiedAuxVarDepth d r m) K (auxiliaryMonomial K d r κ δ i)) (fun i =>
        (δ : ℝ) * M + (interpolationExponent d κ i : ℝ) * E)
    fun i _ => mem_weightAtMost_mono3 (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (monomial_factor_lift_weight_bound ω κ δ i)
  refine mem_weightAtMost_mono3 (le_of_eq ?_) (mul_mem_weightAtMost h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, sum_const_fin_partition, ← Finset.sum_mul]
  ring

end F

theorem interpolated_product_weight_bounds : interpolatedProductWeightBounds := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 hjBound
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (interpolationExponent d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (degreeStepFactor d κ (k + 1) : ℝ) :=
    sum_fin_filter_lt_eq_sum_range hjBound (fun k => (degreeStepFactor d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := interpolated_product_lift_weight_le (p := p) (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
      (r := r) (m := m) (1 : AuxVar2 r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [sum_const_erase_fin hd]; linarith) (j + 1)
    refine mem_weightAtMost_mono3 ?_ H
    rw [hsum]
    have h1 := scaled_sum_le_next_order hd κ (j + 1)
    have h2 := geometric_order_mono hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := first_order_le_successor_order hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * degreeStepFactor d κ (d + 1) ≤ requiredDegree d r s l m κ := by
      have hMulPowPos : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1)) hMulPowPos
      unfold requiredDegree
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), degreeStepFactor d κ (k + 1) ≤ requiredDegree d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), degreeStepFactor d κ (k + 1) : ℕ) : ℝ) ≤ (requiredDegree d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ AuxVar2.a) (max (τ AuxVar2.b) (τ AuxVar2.c)) := (hτ _).trans (le_max_left _ _)
    have H := interpolated_product_lift_weight_le (p := p) (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)
        (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ AuxVar2.a) (max (τ AuxVar2.b) (τ AuxVar2.c))) (E := ((d : ℝ) - 1) * τ AuxVar2.c + τ AuxVar2.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [sum_const_erase_fin hd i]; linarith) (j + 1)
    refine mem_weightAtMost_mono3 ?_ H
    simp only [indicatorWeight]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ AuxVar2.a) (max (τ AuxVar2.b) (τ AuxVar2.c)) ≤ d * κ * max (τ AuxVar2.a)
        (max (τ AuxVar2.b) (τ AuxVar2.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end ArithmeticCore.A
