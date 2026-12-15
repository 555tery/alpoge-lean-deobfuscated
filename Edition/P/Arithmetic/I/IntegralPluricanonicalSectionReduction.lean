/- Reading edition
Defines integral pluricanonical sections independently of the separating reduction
parameter and proves that under good reduction their integral generators span the reduced
pluricanonical space.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndReductionOfSections
public import P.Arithmetic.P.PluricanonicalSpacesUnderReduction
public import P.Arithmetic.L.LiftingSeparatingResidueParameters
public import P.Arithmetic.S.SpecializationPreservingDivisorBounds
public import P.Arithmetic.P.PluricanonicalSectionsUnderAutomorphisms

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

variable (R F) in
structure IsIntegralSection (x z : K) (n : ℕ) (h : K) : Prop where
  mem_sections : h ∈ descendedPluricanonicalSpace F k L x n
  mem : algebraMap K L (h / derivativeWrt F x z ^ n) ∈ R.W

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] [IsGalois F k]
  [CharZero F] {x z z' : K} {m n : ℕ}

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem IsIntegralSection.mul {h h' : K} (hh : R.IsIntegralSection F x z m h)
    (hh' : R.IsIntegralSection F x z n h') : R.IsIntegralSection F x z (m + n) (h * h') := by
  refine ⟨mul_mem_regularFunctions hh.mem_sections hh'.mem_sections, ?_⟩
  have e : h * h' / derivativeWrt F x z ^ (m + n) = h / derivativeWrt F x z ^ m * (h' / derivativeWrt F x z ^ n) := by
    rw [pow_add, div_mul_div_comm]
  rw [e, map_mul]
  exact mul_mem hh.mem hh'.mem

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] [IsGalois F k] [CharZero F] in
variable (F) in
theorem IsSeparatingReduction.transcendental_of_map (hz : R.IsSeparatingReduction (algebraMap K L z)) : Transcendental F z :=
  (transcendental_base_change_iff k L).1 hz.isSeparating.1

omit [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem IsSeparatingReduction.differential_x_functional_ne_zero (hx : Transcendental F x) (hz : R.IsSeparatingReduction (algebraMap K L z)) :
    derivativeWrt F x z ≠ 0 := by
  intro h0
  have e := differential_base_change k L hx z
  rw [h0, map_zero] at e
  exact (isSeparating_iff_derivative_ne_zero (separating_of_transcendental_map k L hx)).1 hz.isSeparating e.symm

omit [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
theorem div_deriv_pow_mem_sections_iff (hx : Transcendental F x) (hz : Transcendental F z) {h : K} :
    h / derivativeWrt F x z ^ n ∈ descendedPluricanonicalSpace F k L z n ↔ h ∈ descendedPluricanonicalSpace F k L x n := by
  rw [mem_descended_pluricanonical_space, mem_descended_pluricanonical_space, map_div₀, map_pow, differential_base_change k L hx]
  exact (pluricanonical_change_parameter (separating_of_transcendental_map k L hx) (separating_of_transcendental_map k L hz) n _).symm

theorem IsSeparatingReduction.valuation_deriv_eq (hx : Transcendental F x) (hz : R.IsSeparatingReduction (algebraMap K L z))
    (hz' : R.IsSeparatingReduction (algebraMap K L z')) :
    R.valuation4 (algebraMap K L (derivativeWrt F x z)) = R.valuation4 (algebraMap K L (derivativeWrt F x z')) := by
  have hX := separating_of_transcendental_map k L hx
  rw [differential_base_change k L hx, differential_base_change k L hx,
    derivative_chain_rule2 hX hz.isSeparating (algebraMap K L z'), map_mul,
    hz.deriv_valuation_eq_one hz'.mem hz'.reductionCondition, mul_one]

theorem isIntegralSection_iff_change_param (hx : Transcendental F x) (hz : R.IsSeparatingReduction (algebraMap K L z))
    (hz' : R.IsSeparatingReduction (algebraMap K L z')) {h : K} :
    R.IsIntegralSection F x z n h ↔ R.IsIntegralSection F x z' n h := by
  have key : algebraMap K L (h / derivativeWrt F x z ^ n) ∈ R.W ↔ algebraMap K L (h / derivativeWrt F x z' ^ n) ∈ R.W := by
    simp only [mem_iff_valuation_le_one, map_div₀, map_pow, IsSeparatingReduction.valuation_deriv_eq hx hz hz']
  exact ⟨fun hh => ⟨hh.mem_sections, key.1 hh.mem⟩, fun hh => ⟨hh.mem_sections, key.2 hh.mem⟩⟩

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] [Algebra.IsPushout F K k L] [IsGalois F k]
  [CharZero F] in
theorem HasIndependentReductions.integral_sum_iff_coeff_mem {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, e a ∈ descendedPluricanonicalSpace F k L x n)
    (ho : R.HasIndependentReductions fun a => algebraMap K L (e a / derivativeWrt F x z ^ n)) (c : ι → F) :
    R.IsIntegralSection F x z n (∑ a, c a • e a) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  have hs : (∑ a, c a • e a) / derivativeWrt F x z ^ n = ∑ a, c a • (e a / derivativeWrt F x z ^ n) := by
    rw [Finset.sum_div]
    simp only [smul_div_assoc]
  constructor
  · intro hh
    have hm := hh.mem
    rw [hs] at hm
    exact (HasIndependentReductions.sum_mem_iff_coeffs_mem ho c).1 hm
  · intro hc
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (he a), ?_⟩
    rw [hs]
    exact (HasIndependentReductions.sum_mem_iff_coeffs_mem ho c).2 hc

omit [IsAlgClosed residueField6] in
theorem IsGoodReductionOver.exists_integral_section_basis (h : R.IsGoodReductionOver K) (hx : Transcendental F x)
    (hz : R.IsSeparatingReduction (algebraMap K L z)) (n : ℕ) :
    ∃ e : Basis (Fin (finrank F (descendedPluricanonicalSpace F k L x n))) F (descendedPluricanonicalSpace F k L x n),
      (R.HasIndependentReductions fun a => algebraMap K L ((e a : K) / derivativeWrt F x z ^ n)) ∧
      ∀ c : Fin (finrank F (descendedPluricanonicalSpace F k L x n)) → F,
        R.IsIntegralSection F x z n (∑ a, c a • (e a : K)) ↔ ∀ a, algebraMap F L (c a) ∈ R.W := by
  classical
  have hzt := hz.transcendental_of_map F
  have hw : derivativeWrt F x z ^ n ≠ 0 := pow_ne_zero _ (hz.differential_x_functional_ne_zero hx)
  have := regularFunctions_finiteDimensional k L hzt n
  obtain ⟨e', heBound2⟩ := h.exists_basis_independent_reduction (descendedPluricanonicalSpace F k L z n)
  let φ : K ≃ₗ[F] K := (LinearEquiv.smulOfNeZero K K _ hw).restrictScalars F
  have hφ : ∀ g, φ g = derivativeWrt F x z ^ n * g := fun g => rfl
  have hMapEq12 : (descendedPluricanonicalSpace F k L z n).map (φ : K →ₗ[F] K) = descendedPluricanonicalSpace F k L x n := by
    ext g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, hφ]
    constructor
    · rintro ⟨g', hg', rfl⟩
      rw [← div_deriv_pow_mem_sections_iff hx hzt, mul_div_cancel_left₀ _ hw]
      exact hg'
    · intro hg
      exact ⟨g / derivativeWrt F x z ^ n, (div_deriv_pow_mem_sections_iff hx hzt).2 hg, mul_div_cancel₀ _ hw⟩
  let ψ := φ.ofSubmodules _ _ hMapEq12
  have hr : finrank F (descendedPluricanonicalSpace F k L z n) = finrank F (descendedPluricanonicalSpace F k L x n) := ψ.finrank_eq
  let e := (e'.map ψ).reindex (finCongr hr)
  have he : ∀ a, (e a : K) / derivativeWrt F x z ^ n = e' ((finCongr hr).symm a) := fun a => by
    simp only [e, Basis.reindex_apply, Basis.map_apply, ψ, LinearEquiv.ofSubmodules_apply, hφ]
    exact mul_div_cancel_left₀ _ hw
  have ho : R.HasIndependentReductions fun a => algebraMap K L ((e a : K) / derivativeWrt F x z ^ n) := by
    convert heBound2.comp (finCongr hr).symm.injective using 2 with a
    simp only [Function.comp_apply, he]
  exact ⟨e, ho, fun c => HasIndependentReductions.integral_sum_iff_coeff_mem (fun a => (e a).2) ho c⟩

theorem IsGoodReductionOver.span_reduced_integral_generators (h : R.IsGoodReductionOver K) (hx : Transcendental F x)
    (hz : R.IsSeparatingReduction (algebraMap K L z)) (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) {ι : Type} [Fintype ι] {e : ι → K}
    (he : ∀ a, R.IsIntegralSection F x z n (e a))
    (hgen : ∀ f, R.IsIntegralSection F x z n f →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • e i) :
    Submodule.span residueField6 (Set.range fun a => R.residueMap8 (algebraMap K L (e a / derivativeWrt F x z ^ n))) =
      pluricanonicalSpace residueField6 (R.residueMap8 (algebraMap K L z)) n := by
  obtain ⟨sp, homogeneous_eq_span_variable_pow⟩ := h.is_good_reduction.exists_preserving_specialization
  have hzt := hz.transcendental_of_map F
  have hw : derivativeWrt F x z ^ n ≠ 0 := pow_ne_zero _ (hz.differential_x_functional_ne_zero hx)
  rw [homogeneous_eq_span_variable_pow.residue_pluricanonical_eq_stage h.is_good_reduction hz n]
  refine homogeneous_eq_span_variable_pow.reduced_span_eq_of_integral_generators h (D := (n : ℤ) • differentialDivisor k (algebraMap K L z))
    (E := descendedPluricanonicalSpace F k L z n) ?_ (span_regularFunctions_eq_pluricanonical k L hzt n) (fun i => ?_) (fun i => (he i).mem) ?_
  · have := two_genus_le_pluricanonical_degree hz.isSeparating hn hg
    omega
  · exact (div_deriv_pow_mem_sections_iff hx hzt).2 (he i).mem_sections
  · intro f hf hResult3
    have hf' : f * derivativeWrt F x z ^ n ∈ descendedPluricanonicalSpace F k L x n := by
      rw [← div_deriv_pow_mem_sections_iff hx hzt, mul_div_cancel_right₀ _ hw]
      exact hf
    obtain ⟨c, hc, hfc⟩ := hgen _ ⟨hf', by rwa [mul_div_cancel_right₀ _ hw]⟩
    refine ⟨c, hc, ?_⟩
    calc f = f * derivativeWrt F x z ^ n / derivativeWrt F x z ^ n := (mul_div_cancel_right₀ f hw).symm
      _ = ∑ i, c i • (e i / derivativeWrt F x z ^ n) := by
        rw [hfc, Finset.sum_div]
        simp only [smul_div_assoc]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
