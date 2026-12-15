/- Reading edition
For a good reduction parameter, pole divisor degrees match after reduction and genus can
only drop. With equal genus, Riemann–Roch spaces and regular functions lift from the
residue curve.
-/

module
public import P.Arithmetic.G.GoodReductionPreservesIntegrality
public import P.Arithmetic.I.IndependentReductionAndDimension

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

variable {t : L}

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
private theorem ne_zero_of_transcendental {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem IsGoodReductionParameter.pole_degree_eq (ht : R.IsGoodReductionParameter t) :
    (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻.degree = (principalDivisorOfFunction k t)⁻.degree := by
  rw [degree_pole_divisor_eq_finrank ht.transcendental, degree_pole_divisor_eq_finrank (transcendental_of_residue_transcendental ht.transcendental), ht.finrank_eq]

theorem IsGoodReductionParameter.reduction_mem_riemannRoch (ht : R.IsGoodReductionParameter t) {m : ℕ} {f : L}
    (hf : f ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻)) : R.residueMap8 f ∈ combinedStageValue (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) := by
  have hScalarCondition : t ≠ 0 := ne_zero_of_transcendental (transcendental_of_residue_transcendental ht.transcendental)
  have hSubNe4 : R.residueMap8 t ≠ 0 := ne_zero_of_transcendental ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [reduce_of_not_mem hW]
    exact (combinedStageValue _).zero_mem
  rw [mem_pole_space_iff_regular_both hScalarCondition] at hf
  rw [mem_pole_space_iff_regular_both hSubNe4]
  refine ⟨ht.reduce_mem_integral_closure hf.1, ?_⟩
  have h2 := ht.inv2.reduce_mem_integral_closure hf.2
  rwa [reduce_mul3 hW (pow_mem ht.inv2.mem m), reduce_pow2, reduce_inv] at h2

theorem IsGoodReductionParameter.residue_genus_le_genus (ht : R.IsGoodReductionParameter t) : genus2 residueField6 boundedField ≤ genus2 k L := by
  have hnNonneg : 0 < (principalDivisorOfFunction k t)⁻.degree := pole_divisor_degree_pos (transcendental_of_residue_transcendental ht.transcendental)
  set m : ℕ := 2 * (genus2 k L + genus2 residueField6 boundedField) with hm
  have hmn : (m : ℤ) ≤ m * (principalDivisorOfFunction k t)⁻.degree := le_mul_of_one_le_right (by positivity) hnNonneg
  have hd : (m • (principalDivisorOfFunction k t)⁻).degree = m * (principalDivisorOfFunction k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻).degree = m * (principalDivisorOfFunction k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.pole_degree_eq]
  have hg0 : (0 : ℤ) ≤ genus2 residueField6 boundedField := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ genus2 k L := Nat.cast_nonneg _
  have aut_preserves_and_inverse : (m : ℤ) = 2 * ((genus2 k L : ℤ) + genus2 residueField6 boundedField) := by rw [hm]; push_cast; ring
  have e := riemann_roch_eq_of_degree_ge (D := m • (principalDivisorOfFunction k t)⁻) (by rw [hd]; linarith)
  have hIdentity5 := riemann_roch_eq_of_degree_ge (D := m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) (by rw [hdb]; linarith)
  have hle : divisorSpaceDimension (m • (principalDivisorOfFunction k t)⁻) ≤ divisorSpaceDimension (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) :=
    ht.finrank_le_of_reductions_mem fun _ hf => ht.reduction_mem_riemannRoch hf
  have hle' : (divisorSpaceDimension (m • (principalDivisorOfFunction k t)⁻) : ℤ) ≤ divisorSpaceDimension (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at hIdentity5
  have : (genus2 residueField6 boundedField : ℤ) ≤ genus2 k L := by linarith
  exact_mod_cast this

theorem IsGoodReductionParameter.exists_lift_riemannRoch (ht : R.IsGoodReductionParameter t) (hg : genus2 k L = genus2 residueField6 boundedField) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ combinedStageValue (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻),
      ∃ f ∈ combinedStageValue (m • (principalDivisorOfFunction k t)⁻), f ∈ R.W ∧ R.residueMap8 f = b := by
  have hnNonneg : 0 < (principalDivisorOfFunction k t)⁻.degree := pole_divisor_degree_pos (transcendental_of_residue_transcendental ht.transcendental)
  refine ⟨2 * genus2 k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * genus2 k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (principalDivisorOfFunction k t)⁻.degree := le_mul_of_one_le_right (by positivity) hnNonneg
  have hd : (m • (principalDivisorOfFunction k t)⁻).degree = m * (principalDivisorOfFunction k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻).degree = m * (principalDivisorOfFunction k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.pole_degree_eq]
  push_cast at hm'
  have e := riemann_roch_eq_of_degree_ge (D := m • (principalDivisorOfFunction k t)⁻) (by rw [hd]; linarith)
  have hIdentity5 := riemann_roch_eq_of_degree_ge (D := m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at hIdentity5
  have hle : (divisorSpaceDimension (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻) : ℤ) ≤ divisorSpaceDimension (m • (principalDivisorOfFunction k t)⁻) := by linarith
  have hres := ht.reduced_submodule_eq_of_finrank_le (E := combinedStageValue (m • (principalDivisorOfFunction k t)⁻)) (E' := combinedStageValue (m • (principalDivisorOfFunction residueField6 (R.residueMap8 t))⁻))
    (fun _ hf => ht.reduction_mem_riemannRoch hf) (by exact_mod_cast hle)
  rw [← hres, mem_reducedSubmodule_iff] at hb
  exact hb

theorem IsGoodReductionParameter.exists_lift_regular (ht : R.IsGoodReductionParameter t) (hg : genus2 k L = genus2 residueField6 boundedField) {b : boundedField}
    (hb : b ∈ affineRegularRing residueField6 (R.residueMap8 t)) : ∃ f ∈ affineRegularRing k t, f ∈ R.W ∧ R.residueMap8 f = b := by
  have hScalarCondition : t ≠ 0 := ne_zero_of_transcendental (transcendental_of_residue_transcendental ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.exists_lift_riemannRoch hg
  obtain ⟨m₁, hm₁⟩ := regular_iff_eventually_mem_pole_space.mp hb
  obtain ⟨f, hf, hResult3, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((mem_pole_space_iff_regular_both hScalarCondition _).mp hf).1, hResult3, hfb⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
