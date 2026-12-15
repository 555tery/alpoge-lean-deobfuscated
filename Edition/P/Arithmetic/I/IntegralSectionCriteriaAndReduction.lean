/- Reading edition
Characterizes integral sections through integral coordinates or polynomial coefficients in
a frame and shows that normalized sections remain pluricanonical after reduction.
-/

module
public import P.Arithmetic.I.IntegralPluricanonicalSectionReduction
public import P.Arithmetic.P.PolynomialIntegralityAndFrameDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem IsIntegralSection.smul {x z h : K} {n : ℕ} (hh : R.IsIntegralSection F x z n h) {c : F}
    (hc : algebraMap F L c ∈ R.W) : R.IsIntegralSection F x z n (c • h) := by
  refine ⟨Submodule.smul_mem _ c hh.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K L]
  exact mul_mem hc hh.mem

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [hasGraphSizeBound k L] [IsGalois F k] [CharZero F] {x z : K} {n : ℕ}

variable (k L) in
include k L in
theorem deriv_self_of_transcendental (hx : Transcendental F x) : derivativeWrt F x x = 1 :=
  (algebraMap K L).injective (by
    rw [differential_base_change k L hx, derivative_self (separating_of_transcendental_map k L hx), map_one])

theorem integral_section_self_iff (hx : Transcendental F x) {h : K} :
    R.IsIntegralSection F x x n h ↔ h ∈ descendedPluricanonicalSpace F k L x n ∧ algebraMap K L h ∈ R.W := by
  have e : h / derivativeWrt F x x ^ n = h := by rw [deriv_self_of_transcendental k L hx, one_pow, div_one]
  constructor
  · intro hh
    have hm := hh.mem
    rw [e] at hm
    exact ⟨hh.mem_sections, hm⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    rwa [e]

theorem HasIndependentReductions.integral_section_self_iff (hx : Transcendental F x) {ι : Type} [Fintype ι] {e : ι → K}
    (he : Submodule.span F (Set.range e) = descendedPluricanonicalSpace F k L x n)
    (ho : R.HasIndependentReductions fun a => algebraMap K L (e a)) {h : K} :
    R.IsIntegralSection F x x n h ↔ ∃ c : ι → F, (∀ a, algebraMap F L (c a) ∈ R.W) ∧ h = ∑ a, c a • e a := by
  have e1 : ∀ g : K, g / derivativeWrt F x x ^ n = g := fun g =>
    by rw [deriv_self_of_transcendental k L hx, one_pow, div_one]
  have heBound2 : ∀ a, e a ∈ descendedPluricanonicalSpace F k L x n := fun a => he ▸ Submodule.subset_span ⟨a, rfl⟩
  have ho' : R.HasIndependentReductions fun a => algebraMap K L (e a / derivativeWrt F x x ^ n) := by simpa only [e1] using ho
  constructor
  · intro hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (he ▸ hh.mem_sections)
    exact ⟨c, (HasIndependentReductions.integral_sum_iff_coeff_mem heBound2 ho' c).1 hh, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (HasIndependentReductions.integral_sum_iff_coeff_mem heBound2 ho' c).2 hc

variable [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

theorem IsFrame2.integral_section_iff_coeffs_integral (hx : Transcendental F x)
    (hz : R.IsSeparatingReduction (algebraMap K L z)) {u w y h : K} {N : ℕ}
    (hf : R.IsFrame2 (algebraMap K L u) fun j : Fin N => algebraMap K L w ^ (j : ℕ))
    (hu : R.IsSeparatingReduction (algebraMap K L u)) (hy : R.valuation4 (algebraMap K L y) = 1)
    (hh : h ∈ descendedPluricanonicalSpace F k L x n) {A : F[X][Y]} (hA : A.degree < N)
    (he : aevalAeval u w A * derivativeWrt F x u ^ n = h * y) :
    R.IsIntegralSection F x z n h ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  rw [isIntegralSection_iff_change_param hx hz hu]
  have hd : derivativeWrt F x u ^ n ≠ 0 := pow_ne_zero _ (hu.differential_x_functional_ne_zero hx)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have e : h / derivativeWrt F x u ^ n = aevalAeval u w A / y := by
    rw [div_eq_div_iff hd hy0]
    exact he.symm
  have hWitness : algebraMap K L (h / derivativeWrt F x u ^ n) ∈ R.W ↔ algebraMap K L (aevalAeval u w A) ∈ R.W := by
    rw [e, map_div₀, mem_iff_valuation_le_one, mem_iff_valuation_le_one, map_div₀, hy, div_one]
  rw [← hf.mapped_aeval_aeval_mem_iff_coeff_mem hA, ← hWitness]
  exact ⟨fun hh' => hh'.mem, fun hm => ⟨hh, hm⟩⟩

theorem IsIntegralSection.normalized_mem_and_reduced_mem {sp : Place2 k L → Place2 residueField6 boundedField} (homogeneous_eq_span_variable_pow : R.preservesStageValues sp)
    (hg : R.IsGoodReduction) (hx : Transcendental F x) (hz : R.IsSeparatingReduction (algebraMap K L z)) {h : K}
    (hh : R.IsIntegralSection F x z n h) :
    algebraMap K L (h / derivativeWrt F x z ^ n) ∈ pluricanonicalSpace k (algebraMap K L z) n ∧
      R.residueMap8 (algebraMap K L (h / derivativeWrt F x z ^ n)) ∈ pluricanonicalSpace residueField6 (R.residueMap8 (algebraMap K L z)) n := by
  have h1 : algebraMap K L (h / derivativeWrt F x z ^ n) ∈ pluricanonicalSpace k (algebraMap K L z) n :=
    (div_deriv_pow_mem_sections_iff hx (hz.transcendental_of_map F)).2 hh.mem_sections
  refine ⟨h1, ?_⟩
  rw [homogeneous_eq_span_variable_pow.residue_pluricanonical_eq_stage hg hz n]
  exact homogeneous_eq_span_variable_pow _ _ h1

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
