/- Reading edition
Establishes derivative ideal containments under coordinate chart transformations, reducing
the guaranteed exceptional factor exponent from m to m − j after j iterations.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.C.CoordinateDerivationsUnderBlowupChart
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.L.LogarithmicDerivativeIdeals

namespace SchemeGeometry
namespace CoordinateDerivations2

private theorem derivation_finset_sum_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem derivation_smul_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem chart_partial_mem_sup
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hMemT11 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (hIndexJ : Ideal.span {coord2 k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (derivIdeal k J) ≤ Ideal.span {coord2 k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    partialDerivation2 k ι S₁ i g ∈ L ⊔ L' := by
  have hMapSpan : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      partialDerivation2 k ι S₁ i x ∈ Ideal.span {coord2 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : partialDerivation2 k ι S₁ i (φ f)
        = coord2 k ι S₁ s * φ (partialDerivation2 k ι S i f) :=
      chartDeriv_map_of_mem_ne k ι S S₁ φ T s hSmoothEtale hs hout i hMemT11 his f
    have h2 : φ (partialDerivation2 k ι S i f) ∈ Ideal.map φ (derivIdeal k J) :=
      Ideal.mem_map_of_mem φ
        (deriv_mem_derivIdeal k J (partialDerivation2 k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have hG4 : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {coord2 k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [hMapSpan, ← hIndexJ]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : coord2 k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [hMapSpan, ← hIndexJ]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := deriv_mem_of_mem_span (partialDerivation2 k ι S₁ i) hG4 hgen hmem
  have hD2 : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s) = 0 :=
    partial_derivation_coord_of_ne k ι S₁ i s his
  have hDerivPowZero : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hD2, smul_zero, smul_zero]
  have hExp : partialDerivation2 k ι S₁ i (coord2 k ι S₁ s ^ (c + 1) * g)
      = coord2 k ι S₁ s ^ (c + 1) * partialDerivation2 k ι S₁ i g := by
    rw [Derivation.leibniz, hDerivPowZero, smul_zero, add_zero, smul_eq_mul]
  rw [hExp] at key
  obtain ⟨w, hw, hwAux3⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : coord2 k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (partialDerivation2 k ι S₁ i g - w) * coord2 k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -hwAux3
  have h1 : partialDerivation2 k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : partialDerivation2 k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem map_relative_deriv_ideal_le [Fintype ι]
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hMemT11 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (hIndexJ : Ideal.map φ J ≤ Ideal.span {coord2 k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (logDerivIdeal k (Ideal.span {coord2 k ι S i}) J)
      ≤ Ideal.span {coord2 k ι S₁ s ^ (m - 1)}
          * logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hEval15 : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = coord2 k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (hIndexJ (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      partialDerivation2 k ι S₁ j ∈ preservingDerivations k (Ideal.span {coord2 k ι S₁ i}) := by
    intro j hj
    rw [mem_preservingDerivations_span_singleton]
    rw [partial_derivation_coord_of_ne k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have hCoordSmulDeriv : (coord2 k ι S₁ i) • partialDerivation2 k ι S₁ i
      ∈ preservingDerivations k (Ideal.span {coord2 k ι S₁ i}) :=
    smul_mem_preservingDerivations k (Ideal.span {coord2 k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (partialDerivation2 k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, logDerivIdeal_le_iff]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := hEval15 f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨coord2 k ι S₁ s * f₁, ?_, ?_⟩
    · exact le_logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := hEval15 f hf
    have hpd : ∀ j : ι, j ≠ i →
        partialDerivation2 k ι S₁ j f₁ ∈ logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ := by
      intro j hj
      exact deriv_mem_logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁
        (partialDerivation2 k ι S₁ j) (htan j hj) hf₁
    have hEventually7 : coord2 k ι S₁ i * partialDerivation2 k ι S₁ i f₁
        ∈ logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ := by
      have h := deriv_mem_logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁
        ((coord2 k ι S₁ i) • partialDerivation2 k ι S₁ i) hCoordSmulDeriv hf₁
      rwa [derivation_smul_apply] at h
    have hNondeg4 : D (coord2 k ι S i) ∈ Ideal.span {coord2 k ι S i} :=
      (mem_preservingDerivations_span_singleton k (coord2 k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hNondeg4
    have hDf : φ (D f) = ∑ j : ι, φ (D (coord2 k ι S j)) * φ (partialDerivation2 k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (coord2 k ι S j) * partialDerivation2 k ι S j f := by
        conv_lhs => rw [derivation_eq_sum_partials k ι S D]
        rw [derivation_finset_sum_apply]
        exact Finset.sum_congr rfl (fun j _ => derivation_smul_apply _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (partialDerivation2 k ι S i f)
          = coord2 k ι S₁ s ^ e * partialDerivation2 k ι S₁ i f₁ :=
        map_deriv_of_mem_ne_factor k ι S S₁ φ T s hSmoothEtale hs hout hnzd i hMemT11 his f f₁ e hfe
      have h2 : φ (D (coord2 k ι S i)) = φ a * (coord2 k ι S₁ i * coord2 k ι S₁ s) := by
        rw [← ha, map_mul, hSmoothEtale i hMemT11 his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * coord2 k ι S₁ s * (coord2 k ι S₁ i * partialDerivation2 k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ hEventually7, by ring⟩
    · have hAux : φ (partialDerivation2 k ι S j f)
          ∈ Ideal.span {coord2 k ι S₁ s ^ e}
              * logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ := by
        by_cases hjT : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := map_deriv_center_factor k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 hnzd f f₁ e hfe
            have hSumBound : coord2 k ι S₁ s * partialDerivation2 k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, coord2 k ι S₁ l * partialDerivation2 k ι S₁ l f₁
                ∈ logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (le_logDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact hEventually7
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hSumBound, rfl⟩
          · have h1 :=
              map_deriv_of_mem_ne_factor k ι S S₁ φ T s hSmoothEtale hs hout hnzd j hjT hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            map_deriv_of_not_mem_factor k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 j hjT f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨coord2 k ι S₁ s * partialDerivation2 k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ hAux

theorem map_iterated_relative_deriv_ideal_le [Fintype ι]
    (hSmoothEtale : ∀ i ∈ T, i ≠ s → φ (coord2 k ι S i) = coord2 k ι S₁ i * coord2 k ι S₁ s)
    (hs : φ (coord2 k ι S s) = coord2 k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coord2 k ι S i) = coord2 k ι S₁ i)
    (hsMem19 : s ∈ T) (hnzd : coord2 k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hMemT11 : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (hIndexJ : Ideal.map φ J ≤ Ideal.span {coord2 k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (iteratedLogDerivIdeal k (Ideal.span {coord2 k ι S i}) j J)
      ≤ Ideal.span {coord2 k ι S₁ s ^ (m - j)}
          * iteratedLogDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [iteratedLogDerivIdeal_zero, iteratedLogDerivIdeal_zero, Nat.sub_zero]
      exact hIndexJ
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := map_relative_deriv_ideal_le k ι S S₁ φ T s hSmoothEtale hs hout hsMem19 hnzd i hMemT11 his
        (iteratedLogDerivIdeal k (Ideal.span {coord2 k ι S i}) j J)
        (iteratedLogDerivIdeal k (Ideal.span {coord2 k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [iteratedLogDerivIdeal_succ, iteratedLogDerivIdeal_succ]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end CoordinateDerivations2
end SchemeGeometry
