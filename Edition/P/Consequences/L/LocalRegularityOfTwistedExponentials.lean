/- Reading edition
Tracks polynomial coefficients through iterated derivations to establish local regularity,
simple pole bounds and exponential factorizations at selected marked points.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Finset

namespace LocalSeriesFromPrincipalParts

section Coeffs
variable {E M : Type} [CommRing E]

def CoeffsIn2 (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem coeffs_in_add {g h : MvPolynomial M E} (hg : CoeffsIn2 A g) (hh : CoeffsIn2 A h) :
    CoeffsIn2 A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem coeffs_in_mul {g h : MvPolynomial M E} (hg : CoeffsIn2 A g) (hh : CoeffsIn2 A h) :
    CoeffsIn2 A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem coeffs_in_C {a : E} (ha : a ∈ A) : CoeffsIn2 A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem coeffs_in_one : CoeffsIn2 A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact coeffs_in_C A.one_mem

theorem coeffs_in_X_mul {g : MvPolynomial M E} (i : M) (hg : CoeffsIn2 A g) :
    CoeffsIn2 A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem coeffs_in_sum {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, CoeffsIn2 A (g x)) : CoeffsIn2 A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem coeffs_in_rat_smul [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : CoeffsIn2 A g) : CoeffsIn2 A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem coeffs_in_directional_operator [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : CoeffsIn2 A g) : CoeffsIn2 A (weightedCoeffDerivative D g) := by
  classical
  unfold weightedCoeffDerivative
  refine coeffs_in_sum fun i _ => coeffs_in_X_mul i (coeffs_in_sum fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem coeffs_in_iterate {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, CoeffsIn2 A g → CoeffsIn2 A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : CoeffsIn2 A g) :
    CoeffsIn2 A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem coeffs_in_twisted_exp_coeff [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, CoeffsIn2 A g → CoeffsIn2 A (δ g)) {f : MvPolynomial M E} (hf : CoeffsIn2 A f) (m : ℕ) :
    CoeffsIn2 A (PowerSeries.coeff m (frobeniusRootMatrix δ f)) := by
  unfold frobeniusRootMatrix
  rw [PowerSeries.coeff_mk]
  exact coeffs_in_rat_smul hq _
    (coeffs_in_iterate (fun g hg => coeffs_in_add (hδ g hg) (coeffs_in_mul hf hg)) m coeffs_in_one)

theorem directional_operator_eq_zero [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : weightedCoeffDerivative D g = 0 := by
  unfold weightedCoeffDerivative
  simp [h]

theorem directional_operator_C [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    weightedCoeffDerivative D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold weightedCoeffDerivative
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section SaturatedFiltration
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type}
  [DecidableEq ι] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem left_pd_left_param (j j' : 𝓑.Index2) :
    Y.pd (.inl j') (Y.chartDisplacement (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [IndependentDifferentialExtension.chartDisplacement, map_sub, Y.hPdYZero, Y.pd_algebraMap, P.pd_apply_x]
  split_ifs with h h' h'
  · rw [𝓑.hTrans4, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem left_pd_inv_right_param (j : 𝓑.Index2) (l : ι) : Y.pd (.inl j) (Y.chartDisplacement (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, IndependentDifferentialExtension.chartDisplacement, map_sub, Y.hPdYZero, Y.pd_algebraMap, P.pd_apply_x]
  simp

theorem rat_smul_mem_subalgebra2 (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem linear_form_regular_off_selected (𝒪 : KernelLocalData Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.regularKernelPart l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.normalizedKernelTaylorCoeff l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    CoeffsIn2 (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0)) := by
  refine coeffs_in_sum fun i _ => coeffs_in_X_mul i (coeffs_in_C ?_)
  by_cases hWitness : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := hWitness
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have hNonzero : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [IndependentDifferentialExtension.regularKernelPart, hNonzero] using hreg (p i) 0 l
  · exact hoff _ _ _ hWitness

variable [CharZero k]

def weightedDerivation (s : 𝓑.Index2 → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem weighted_derivation_apply (s : 𝓑.Index2 → P.L) (g : Y.E) :
    weightedDerivation Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [weightedDerivation, Algebra.smul_def]

theorem weighted_derivation_mem_local (𝒪 : KernelLocalData Y) (s : 𝓑.Index2 → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    weightedDerivation Y s a ∈ 𝒪.O l := by
  rw [weighted_derivation_apply]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.bounded_images_form_sublattice _ l a ha) _

theorem series_eq_twisted_exp (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = weightedCoeffDerivative (fun i => ⇑(weightedDerivation Y (kernelCorrectionCoeff P (p i)))) g) :
    Y.kernelSeries p = frobeniusRootMatrix δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0)) := by
  unfold IndependentDifferentialExtension.kernelSeries
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [weighted_derivation_apply]

theorem twisted_exp_coeff_regular (𝒪 : KernelLocalData Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = weightedCoeffDerivative (fun i => ⇑(weightedDerivation Y (kernelCorrectionCoeff P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : CoeffsIn2 (𝒪.O l).toSubring f) (m : ℕ) :
    CoeffsIn2 (𝒪.O l).toSubring (PowerSeries.coeff m (frobeniusRootMatrix δ f)) :=
  coeffs_in_twisted_exp_coeff (fun q _ ha => rat_smul_mem_subalgebra2 Y _ q ha)
    (fun g hg => (hδ g).symm ▸ coeffs_in_directional_operator (fun _ _ ha => weighted_derivation_mem_local Y 𝒪 _ l ha) hg) hf m

theorem iterated_derivation_coeffs_regular (𝒪 : KernelLocalData Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = weightedCoeffDerivative (fun i => ⇑(weightedDerivation Y (kernelCorrectionCoeff P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : CoeffsIn2 (𝒪.O l).toSubring g) :
    CoeffsIn2 (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  coeffs_in_iterate
    (fun g hg => (hδ g).symm ▸ coeffs_in_directional_operator (fun _ _ ha => weighted_derivation_mem_local Y 𝒪 _ l ha) hg) m hg

theorem left_param_mul_exp_coeff_regular (hT : DifferentialSeriesIdentities) (𝒪 : KernelLocalData Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = weightedCoeffDerivative (fun i => ⇑(weightedDerivation Y (kernelCorrectionCoeff P (p i)))) g)
    (hq : ∀ l j, Y.normalizedKernelTaylorCoeff l 0 + kernelCorrectionCoeff P l j • (Y.chartDisplacement (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.Index2) (m : ℕ) (β : M →₀ ℕ) :
    Y.chartDisplacement (.inl j) * (PowerSeries.coeff m
      (frobeniusRootMatrix δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0)))).coeff β ∈
          𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.chartDisplacement (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(kernelCorrectionCoeff P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.paramValue_ne_zero _
  have hDeltaZ : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, directional_operator_C (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, weighted_derivation_apply]
    congr 2
    simp only [z, left_pd_left_param, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p i) 0 +
      kernelCorrectionCoeff P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : CoeffsIn2 (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact coeffs_in_sum fun i _ => coeffs_in_X_mul i (coeffs_in_C (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine coeffs_in_sum (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 hDeltaZ]
  exact coeffs_in_mul (coeffs_in_rat_smul (fun q _ ha => rat_smul_mem_subalgebra2 Y _ q ha) _
    (iterated_derivation_coeffs_regular Y 𝒪 p hδ _ _ (coeffs_in_C (𝒪.paramValue_mem_coord_subalgebra _))))
    (twisted_exp_coeff_regular Y 𝒪 p hδ _ hA _)

theorem nonempty_local_of_prime (hT : DifferentialSeriesIdentities) (𝒪 : KernelLocalData Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = weightedCoeffDerivative (fun i => ⇑(weightedDerivation Y (kernelCorrectionCoeff P (p i)))) g)
    (hreg : ∀ l n i, Y.regularKernelPart l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      frobeniusRootMatrix δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p l) 0)) =
        expSeries2 (MvPolynomial.X i * MvPolynomial.C (Y.chartDisplacement (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.chartDisplacement (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.normalizedKernelTaylorCoeff (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.regularKernelPart (p l) 0 (p i)) := by
    simp only [f, IndependentDifferentialExtension.regularKernelPart, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine directional_operator_eq_zero fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [weighted_derivation_apply]
      simp [w, left_pd_inv_right_param]
    · exact map_zero _
  refine ⟨frobeniusRootMatrix δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine twisted_exp_coeff_regular Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact coeffs_in_sum fun l _ => coeffs_in_X_mul l (coeffs_in_C (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end SaturatedFiltration

end LocalSeriesFromPrincipalParts

open LocalSeriesFromPrincipalParts in
theorem twisted_exp_local_properties : LocalSeriesFromPrincipalParts := by
  intro hT hP hP4 k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := hP4 k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => weightedDerivation Y (kernelCorrectionCoeff P (p i))).1
  rw [series_eq_twisted_exp Y p hδ]
  exact ⟨fun m β v hj hi => twisted_exp_coeff_regular Y 𝒪 p hδ v (linear_form_regular_off_selected Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => left_param_mul_exp_coeff_regular Y hT 𝒪 p hδ hq j m β, nonempty_local_of_prime Y hT 𝒪 p hδ hreg⟩

end ArithmeticResults.Curves2
