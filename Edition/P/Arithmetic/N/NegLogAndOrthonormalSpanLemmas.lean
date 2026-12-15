/- Reading edition
Proves basic rules for the negative logarithm and properties of orthonormal families,
including linear independence, finite dimension and congruence, plus additivity and
monotonicity of a linear functional on locally constant functions.
-/

import P.Arithmetic.A.AveragedVolumesOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module
open scoped NNReal

theorem neg_log_zero : size2 0 = 0 := by simp [size2]

theorem neg_log_one : size2 1 = 0 := by simp [size2]

theorem neg_log_mul {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  simp only [size2, NNReal.coe_mul]
  rw [Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

theorem neg_log_inv (x : ℝ≥0) : size2 x⁻¹ = -size2 x := by
  simp [size2, Real.log_inv]

theorem neg_log_le_of_le {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : size2 y ≤ size2 x := by
  simp only [size2, neg_le_neg_iff]
  exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

theorem dim_prod2 {ι : Type} (s : Finset ι) (f : ι → ℝ≥0) (h : ∀ i ∈ s, f i ≠ 0) :
    size2 (∏ i ∈ s, f i) = ∑ i ∈ s, size2 (f i) := by
  simp only [size2, NNReal.coe_prod]
  rw [Real.log_prod (fun i hi => by exact_mod_cast h i hi), Finset.sum_neg_distrib]

theorem neg_log_pow (x : ℝ≥0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  simp [size2, Real.log_pow]

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {r : ℕ} {e : Fin r → V}

theorem IsOrthonormal2.apply_zero2 (h : IsOrthonormal2 b ν e) : ν 0 = 0 := by
  have h0 := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Valuation.map_zero] at h0
  rw [h0]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)

theorem IsOrthonormal2.apply (h : IsOrthonormal2 b ν e) (i : Fin r) : ν (e i) = 1 := by
  have h1 := h (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : Ω) : Fin r → Ω) j • e j = e i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have := Finset.le_sup (f := fun j => b ((Pi.single i (1 : Ω) : Fin r → Ω) j)) (Finset.mem_univ i)
    simpa using this

theorem IsOrthonormal2.linear_independent2 (h : IsOrthonormal2 b ν e) : LinearIndependent Ω e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h g
  rw [hg, h.apply_zero2] at h1
  have hle : b (g i) ≤ Finset.univ.sup fun j => b (g j) :=
    Finset.le_sup (f := fun j => b (g j)) (Finset.mem_univ i)
  rw [← h1] at hle
  exact (Valuation.zero_iff b).mp (le_antisymm hle (by positivity))

theorem IsOrthonormal2.mem_span_of (v : V) (hWitness : v ∈ Submodule.span Ω (Set.range e)) :
    ∃ a : Fin r → Ω, v = ∑ i, a i • e i := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hWitness
  exact ⟨a, ha.symm⟩

theorem IsOrthonormal2.smul (h : IsOrthonormal2 b ν e) (c : Ω) {v : V} (hWitness : v ∈ Submodule.span Ω (Set.range e)) :
    ν (c • v) = b c * ν v := by
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of v hWitness
  have hc : c • ∑ i, a i • e i = ∑ i, (c * a i) • e i := by
    rw [Finset.smul_sum]; simp [mul_smul]
  rw [hc, h, h]
  simp only [map_mul]
  rw [NNReal.mul_finset_sup]

theorem IsOrthonormal2.norm_add_le_max6 (h : IsOrthonormal2 b ν e) {v w : V} (hWitness : v ∈ Submodule.span Ω (Set.range e))
    (hw : w ∈ Submodule.span Ω (Set.range e)) : ν (v + w) ≤ max (ν v) (ν w) := by
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of v hWitness
  obtain ⟨a', rfl⟩ := IsOrthonormal2.mem_span_of w hw
  have hs : ∑ i, a i • e i + ∑ i, a' i • e i = ∑ i, (a i + a' i) • e i := by
    rw [← Finset.sum_add_distrib]; simp [add_smul]
  rw [hs, h, h, h]
  apply Finset.sup_le
  intro i _
  refine (Valuation.map_add b _ _).trans (max_le_max ?_ ?_)
  · exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
  · exact Finset.le_sup (f := fun j => b (a' j)) (Finset.mem_univ i)

theorem HasOrthogonalBasis.finite_dimensional2 {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) : FiniteDimensional Ω W := by
  obtain ⟨r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem HasOrthogonalBasis.finrank_eq_of_span_eq {W : Submodule Ω V} (h : IsOrthonormal2 b ν e) (hs : Submodule.span Ω (Set.range e) = W) :
    finrank Ω W = r := by
  subst hs
  rw [finrank_span_eq_card h.linear_independent2, Fintype.card_fin]

theorem basis_vector_mem (W : Submodule Ω V) (i : Fin (finrank Ω W)) : base_proof W i ∈ W := by
  unfold base_proof
  split_ifs
  · exact (finBasis Ω W i).2
  · exact W.zero_mem

theorem linearIndependent_and_span_base (W : Submodule Ω V) [FiniteDimensional Ω W] :
    LinearIndependent Ω (base_proof W) ∧ Submodule.span Ω (Set.range (base_proof W)) = W := by
  have hb : base_proof W = W.subtype ∘ finBasis Ω W := by
    have hf : Module.Finite Ω W := inferInstance
    unfold base_proof
    rw [dif_pos hf]
    rfl
  rw [hb]
  refine ⟨(finBasis Ω W).linearIndependent.map' W.subtype (Submodule.ker_subtype W), ?_⟩
  rw [Set.range_comp, Submodule.span_image, (finBasis Ω W).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem IsOrthonormal2.congr {ν' : V → ℝ≥0} (h : IsOrthonormal2 b ν e)
    (hν : ∀ v ∈ Submodule.span Ω (Set.range e), ν v = ν' v) : IsOrthonormal2 b ν' e := by
  intro a
  rw [← hν _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), h]

theorem HasOrthogonalBasis.congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) (hν : ∀ v ∈ W, ν v = ν' v) :
    HasOrthogonalBasis b ν' W := by
  obtain ⟨r, e, hs, he⟩ := h
  exact ⟨r, e, hs, he.congr fun v hWitness => hν v (hs ▸ hWitness)⟩

theorem determinant_norm_congr {ν' : V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ v ∈ W, ν v = ν' v) (he : ∀ i, e i ∈ W) :
    determinantNorm Ω ν e = determinantNorm Ω ν' e := by
  unfold determinantNorm
  congr 1
  funext g
  refine Finset.prod_congr rfl fun i _ => hν _ ?_
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he j)

theorem drop_congr {ν₁ ν₂ nuOnePrime nuTwoPrime : V → ℝ≥0} {W : Submodule Ω V} (h₁ : ∀ v ∈ W, ν₁ v = nuOnePrime v)
    (h₂ : ∀ v ∈ W, ν₂ v = nuTwoPrime v) : drop ν₁ ν₂ W = drop nuOnePrime nuTwoPrime W := by
  unfold drop
  rw [determinant_norm_congr h₁ (basis_vector_mem W), determinant_norm_congr h₂ (basis_vector_mem W)]

end Local

section UniformGrowthWitnessExistence

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem degree_congr {ν ν' : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) :
    avgLogCovolume ν W = avgLogCovolume ν' W := by
  unfold avgLogCovolume
  congr 1
  funext b
  rw [determinant_norm_congr (hν b) (basis_vector_mem W)]

theorem HasGaloisOrthonormalBasis.congr {ν ν' : NormalizedPlace L t → V → ℝ≥0} {W : Submodule Ω V} (h : HasGaloisOrthonormalBasis ν W)
    (hν : ∀ b, ∀ v ∈ W, ν b v = ν' b v) : HasGaloisOrthonormalBasis ν' W := by
  obtain ⟨hl, N, r, e, hs, hr, ha⟩ := h
  have hm : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ W := fun a =>
    hs ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun b => (hl b).congr (hν b), N, r, e, hs, ?_, ?_⟩
  · intro γ b b' hMapEq a
    rw [← hν b' _ (hm a), ← hν b _ (hm _), hr γ b b' hMapEq a]
  · obtain ⟨c, hc, hp⟩ := ha
    exact ⟨c, hc, fun b hb => (hp b hb).congr fun v hWitness => hν b v (hs ▸ hWitness)⟩

def FiniteIntermediateField.baseField9 : FiniteIntermediateField L t := ⟨⊥, inferInstance⟩

theorem hasFiniteDegreeSteps_zero : IsAdmissiblePlaceFunction (0 : NormalizedPlace L t → ℝ) :=
  ⟨⟨FiniteIntermediateField.baseField9, fun _ _ _ => rfl⟩, ⟨1, one_ne_zero, fun _ _ => rfl⟩⟩

theorem IsAdmissiblePlaceFunction.map₂ (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) :
    IsAdmissiblePlaceFunction fun b => f (φ b) (ψ b) := by
  obtain ⟨⟨N₁, h₁⟩, a₁⟩ := hφ
  obtain ⟨⟨N₂, h₂⟩, a₂⟩ := hψ
  have := N₁.2
  have := N₂.2
  refine ⟨⟨⟨N₁.1 ⊔ N₂.1, inferInstance⟩, fun b b' hs => ?_⟩, ?_⟩
  · show f (φ b) (ψ b) = f (φ b') (ψ b')
    rw [h₁ b b' fun a ha => hs a ((le_sup_left : N₁.1 ≤ N₁.1 ⊔ N₂.1) ha),
      h₂ b b' fun a ha => hs a ((le_sup_right : N₂.1 ≤ N₁.1 ⊔ N₂.1) ha)]
  · obtain ⟨a, ha, hp⟩ := hA _ _ a₁ a₂
    exact ⟨a, ha, fun b hb => by obtain ⟨h1, h2⟩ := hp b hb; simp [h1, h2, hf]⟩

variable {I : (NormalizedPlace L t → ℝ) → ℝ}

theorem IsPlaceAverage.map_zero10 (hI : IsPlaceAverage I) : I 0 = 0 := by
  have h := hI.smul 0 0 hasFiniteDegreeSteps_zero
  simpa using h

theorem IsPlaceAverage.sub2 (hI : IsPlaceAverage I) (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) : I (φ - ψ) = I φ - I ψ := by
  have hs : IsAdmissiblePlaceFunction (φ - ψ) := IsAdmissiblePlaceFunction.map₂ hA (fun x y => x - y) (by simp) hφ hψ
  have h := hI.add ψ (φ - ψ) hψ hs
  rw [add_sub_cancel] at h
  linarith

theorem IsPlaceAverage.mono (hI : IsPlaceAverage I) (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {φ ψ : NormalizedPlace L t → ℝ} (hφ : IsAdmissiblePlaceFunction φ) (hψ : IsAdmissiblePlaceFunction ψ) (h : φ ≤ ψ) : I φ ≤ I ψ := by
  have hs : IsAdmissiblePlaceFunction (ψ - φ) := IsAdmissiblePlaceFunction.map₂ hA (fun x y => x - y) (by simp) hψ hφ
  have h0 := hI.nonneg (ψ - φ) hs fun b => sub_nonneg.mpr (h b)
  rw [hI.sub2 hA hψ hφ] at h0
  linarith

theorem IsPlaceAverage.sum2 (hI : IsPlaceAverage I) (hA : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (φ : ι → NormalizedPlace L t → ℝ) (h : ∀ i ∈ s, IsAdmissiblePlaceFunction (φ i)) :
    IsAdmissiblePlaceFunction (∑ i ∈ s, φ i) ∧ I (∑ i ∈ s, φ i) = ∑ i ∈ s, I (φ i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) fun a s ha ih h => ?_
  · simp only [Finset.sum_empty]
    exact ⟨hasFiniteDegreeSteps_zero, hI.map_zero10⟩
  · have h' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨IsAdmissiblePlaceFunction.map₂ hA (fun x y => x + y) (by simp) ha' h'.1, by rw [hI.add _ _ ha' h'.1, h'.2]⟩

end UniformGrowthWitnessExistence

end ArithmeticCore.ValuedFunctionFields
