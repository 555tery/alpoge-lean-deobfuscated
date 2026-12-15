/- Reading edition
Constructs weighted basis setups and reduced four-canonical chart pairs, then transfers a
uniform lattice pair estimate from bounded datum families to families with integral
spanning bases.
-/

module
public import P.Arithmetic.B.BoundedDatumFamiliesAndReindexing
public import P.Arithmetic.H.HeightControlledPolynomialDescent
public import P.Arithmetic.L.LocalLogEvaluationAndUniformThresholds
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues
public import P.Arithmetic.L.LiftingSeparatingPlaneCharts
public import P.Arithmetic.I.IntegralPluricanonicalSectionReduction
public import P.Arithmetic.C.CoveringSeparatingPlaneCharts
public import P.Arithmetic.C.CriticalPolynomialChartFrameConstruction
public import P.Arithmetic.F.FourCanonicalChartLifting

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private def etaWeight (r m : ℕ) : ℕ := 4 * (r * m + 1) - 1

private def branchWeightMultiplier (g r m : ℕ) : ℕ := 3 * m + 2 + (8 * g - 8) * m * (r * m + 1)

private def firstBranchWeight (m : ℕ) : ℕ := 4 * m + 2

private def secondBranchWeight (r m e : ℕ) : ℕ := firstBranchWeight m + (e + 1) * etaWeight r m

private def remainingBranchWeight (g r m e : ℕ) : ℕ := 4 * branchWeightMultiplier g r m - firstBranchWeight m - secondBranchWeight r m e

private theorem remaining_weight_lower_bound_and_sum {g r m e : ℕ} (he : e < (8 * g - 8) * m) :
    4 * m + 4 ≤ remainingBranchWeight g r m e ∧
      remainingBranchWeight g r m e + firstBranchWeight m + secondBranchWeight r m e = 4 * branchWeightMultiplier g r m := by
  unfold remainingBranchWeight secondBranchWeight firstBranchWeight branchWeightMultiplier etaWeight
  have h1 : (e + 1) * (4 * (r * m + 1) - 1) ≤ (8 * g - 8) * m * (4 * (r * m + 1) - 1) :=
    Nat.mul_le_mul_right _ he
  have h2 : 4 * ((8 * g - 8) * m * (r * m + 1)) =
      (8 * g - 8) * m * (4 * (r * m + 1) - 1) + (8 * g - 8) * m := by
    rw [show 4 * (r * m + 1) - 1 = 4 * (r * m) + 3 by omega]
    ring
  generalize (e + 1) * (4 * (r * m + 1) - 1) = a at h1 ⊢
  generalize (8 * g - 8) * m * (4 * (r * m + 1) - 1) = b at h1 h2 ⊢
  generalize (8 * g - 8) * m * (r * m + 1) = c at h2 ⊢
  omega

private abbrev SetupSectionIndex (g : ℕ) (Γ : Type) (r m : ℕ) : Type :=
  (Γ × Fin 3) ⊕ WeightedBasisIndex g ⊕ (Fin 2 ⊕ Unit ⊕ Fin r ⊕ Fin 3 × Fin r × Fin ((8 * g - 8) * m))

private def setupSectionWeight {g : ℕ} {Γ : Type} {r m : ℕ} : SetupSectionIndex g Γ r m → ℕ
  | .inl _ => 4
  | .inr (.inl i) => i.1.1
  | .inr (.inr (.inl _)) => 40
  | .inr (.inr (.inr (.inl _))) => etaWeight r m
  | .inr (.inr (.inr (.inr (.inl _)))) => 4 * branchWeightMultiplier g r m
  | .inr (.inr (.inr (.inr (.inr (j, _, e))))) => ![firstBranchWeight m, secondBranchWeight r m e, remainingBranchWeight g r m e] j

private theorem setup_section_weight_pos {g : ℕ} {Γ : Type} {r m : ℕ} (t : SetupSectionIndex g Γ r m) : 0 < setupSectionWeight t := by
  rcases t with _ | i | _ | _ | _ | ⟨j, i, e⟩
  · simp [setupSectionWeight]
  · exact lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.1 i.1.2).1
  · simp [setupSectionWeight]
  · simp only [setupSectionWeight, etaWeight]; omega
  · simp only [setupSectionWeight, branchWeightMultiplier]; omega
  · have := (remaining_weight_lower_bound_and_sum (r := r) e.2).1
    fin_cases j <;> simp [setupSectionWeight, firstBranchWeight, secondBranchWeight]
    omega

theorem exists_weighted_basis_setup {g : ℕ} (hg : 2 ≤ g) (Γ : Type) [Fintype Γ] (base : Fin 2 → Γ) (r m : ℕ) (hm : 0 < m) :
    ∃ (coefficientSpace : Type) (_ : Fintype coefficientSpace) (wt : coefficientSpace → ℕ) (weight_pos3 : ∀ t, 0 < wt t) (sec : Γ → Fin 3 → coefficientSpace)
      (sectionWeight : ∀ c j, wt (sec c j) = 4) (inf : Fin 2 → coefficientSpace) (infWeight : ∀ j, wt (inf j) = 40)
      (β : BranchSetup ⟨g, hg, Γ, base, coefficientSpace, wt, weight_pos3, sec, sectionWeight, inf, infWeight⟩) (basis : WeightedBasisIndex g → coefficientSpace)
      (basisWeight : ∀ i, wt (basis i) = i.1.1), β.r = r ∧ β.d = m ∧
        WeightedBasisSetup.Admissible5 ⟨⟨g, hg, Γ, base, coefficientSpace, wt, weight_pos3, sec, sectionWeight, inf, infWeight⟩, β, basis, basisWeight⟩ := by
  classical
  let σ : RectangleRepresentation := ⟨g, hg, Γ, base, SetupSectionIndex g Γ r m, setupSectionWeight, setup_section_weight_pos, fun c j => .inl (c, j),
    fun _ _ => rfl, fun j => .inr (.inr (.inl j)), fun _ => rfl⟩
  let β : BranchSetup σ :=
    { r := r, d := m, d_pos := hm, m := r * m + 1, M := branchWeightMultiplier g r m
      eta := .inr (.inr (.inr (.inl ())))
      wtEta := by change etaWeight r m + 1 = _; unfold etaWeight; omega
      top := fun i e => .inr (.inr (.inr (.inr (.inr (0, i, e)))))
      bot := fun i e => .inr (.inr (.inr (.inr (.inr (1, i, e)))))
      eq_zero_of_large_weight := fun _ _ => rfl
      mid2 := fun i => .inr (.inr (.inr (.inr (.inl i))))
      wtMid := fun _ => rfl
      inner2 := fun i e => .inr (.inr (.inr (.inr (.inr (2, i, e)))))
      wtSum := fun _ e => (remaining_weight_lower_bound_and_sum e.2).2 }
  have aux : ∀ l, β.branchLabel l = .inr (.inr l) := by
    rintro (_ | _ | _ | ⟨j, i, e⟩)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  refine ⟨σ.coefficientSpace, σ.coeffFintype, σ.wt, σ.weight_pos3, σ.s, σ.sectionWeight, σ.inf, σ.infWeight, β, fun i => .inr (.inl i), fun _ => rfl,
    rfl, rfl, ⟨⟨?_, fun _ _ => le_rfl, fun _ e => (remaining_weight_lower_bound_and_sum e.2).1⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact Nat.le_succ _
  · intro l l' h
    rw [aux, aux] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  · intro c j l
    rw [aux]
    exact Sum.inr_ne_inl
  · rintro (⟨c, j⟩ | i) (⟨c', j'⟩ | i') h <;> simp_all [σ]
  · intro l i
    rw [aux]
    exact fun h => Sum.inr_ne_inl (Sum.inr_injective h)

theorem Datum3.exists_reduced_four_canonical_pair {g d : ℕ} (hg : 2 ≤ g) {X : Datum3 g d} (hX : X.hasNoSmallResidueChars (gridCoefficientBound g)) {J : ℝ}
    {e : Fin (gridDimension g d) → X.K} (he : X.IsIntegralSpanningBasis J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ la la' : ExtendedGridPoint g d, X.HasReducedChartPair e (X.place l hl) la la' ∧ (∃ G, X.IsFourCanonicalChart e la G) ∧
      ∃ G, X.IsFourCanonicalChart e la' G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hGood := (X.place l hl).good
  have hExpAux3 : ∀ a, (X.place l hl).reduction.IsIntegralSection X.F X.x (X.place l hl).coord 4 (e a) := fun a => by
    show e a ∈ X.levelLattice l hl 4
    rw [← he.unitSublatticeEq l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have hgen : ∀ f, (X.place l hl).reduction.IsIntegralSection X.F X.x (X.place l hl).coord 4 f →
      ∃ c : Fin (gridDimension g d) → X.F, (∀ i, algebraMap X.F X.L (c i) ∈ (X.place l hl).reduction.W) ∧
        f = ∑ i, c i • e i := by
    intro f hf
    have hf' : f ∈ X.levelLattice l hl 4 := hf
    rw [← he.unitSublatticeEq l hl] at hf'
    obtain ⟨c, hc, rfl⟩ := hf'
    exact ⟨c, fun a => ((X.place l hl).liesOver _).2 (hc a), rfl⟩
  have hg2 : 2 ≤ genus2 X.closure2 X.L := by rw [X.genusEq]; exact hg
  have hSpan := hGood.span_reduced_integral_generators hx hz (n := 4) (by norm_num) hg2 hExpAux3 hgen
  have hgb : genus2 (X.place l hl).derivationConstants (X.place l hl).functionField3 = g := hGood.genusEq.symm.trans X.genusEq
  have hA : (((4 : ℕ) : ℤ) • differentialDivisor (X.place l hl).derivationConstants
      ((X.place l hl).reduction.residueMap8 (algebraMap X.K X.L (X.place l hl).coord))).degree = (8 * g - 8 : ℕ) := by
    have hd := (degree_and_dimension_differentialDivisor hz.reductionCondition).1
    rw [hgb] at hd
    rw [map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hg' : 2 * genus2 (X.place l hl).derivationConstants (X.place l hl).functionField3 + 1 ≤ 8 * g - 8 := by rw [hgb]; omega
  obtain ⟨la, la', G, G', hG, hG', -, hAgreeUpper, -⟩ :=
    exists_covering_separating_charts hA hg' (Datum3.nonzero_nat_casts_through_at_place hX hl) le_rfl hSpan
  exact ⟨la, la', ⟨_, G, G', fun _ => rfl, hG, hG', hAgreeUpper⟩,
    Datum3.exists_four_canonical_chart_of_reduction he hl hG, Datum3.exists_four_canonical_chart_of_reduction he hl hG'⟩

theorem controlled_lattice_pair_of_families {g d : ℕ} (hg : 2 ≤ g) {δ : ℝ}
    (h : ∀ (s : WeightedBasisSetup), s.σ.g = g → s.Admissible5 → ∀ (Ω : Type) (V : BoundedDatumFamily s d Ω),
      ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).hasControlledLatticePair (δ * V.J o))
    {Ω : Type} (X : Ω → Datum3 g d) (J : Ω → ℝ) (e : ∀ o, Fin (gridDimension g d) → (X o).K)
    (hX : ∀ o, (X o).hasNoSmallResidueChars (gridCoefficientBound g)) (hIndexJ : ∀ o, (X o).size ≤ J o) (he : ∀ o, (X o).IsIntegralSpanningBasis (J o) (e o)) :
    ∃ ρ > (0 : ℝ), ∀ o, (X o).size ≤ ρ * J o → (X o).hasControlledLatticePair (δ * J o) := by
  classical
  have hJNonneg : ∀ o, 0 ≤ J o := fun o => zero_le_one.trans ((X o).one_le_size.trans (hIndexJ o))
  have hcov : ∀ o, ∃ (la la' : ExtendedGridPoint g d) (G G' : (X o).F[X][Y]), (X o).IsFourCanonicalChart (e o) la G ∧
      (X o).IsFourCanonicalChart (e o) la' G' ∧ (X o).IsChartPairCover (e o) la la' G G' ∧
      ∀ P : Place2 (X o).closure2 (X o).L,
        P.ord2 (algebraMap (X o).K (X o).L (evalLinearTriple (e o) la 0)) + (X o).fourCanonicalDivisor P ≤ 1 :=
    fun o => Datum3.exists_covering_chart_pair hg le_rfl (he o).span_eq
  choose la la' G G' hG hG' hC hS using hcov
  let γ : Ω → Fin 2 ⊕ ExtendedGridPoint g d → ExtendedGridPoint g d := fun o => Sum.elim ![la o, la' o]
    fun ga => if ∃ G, (X o).IsFourCanonicalChart (e o) ga G then ga else la o
  have hγ : ∀ o c, ∃ G, (X o).IsFourCanonicalChart (e o) (γ o c) G := by
    intro o c
    rcases c with b | ga
    · fin_cases b
      · exact ⟨_, hG o⟩
      · exact ⟨_, hG' o⟩
    · by_cases h : ∃ G, (X o).IsFourCanonicalChart (e o) ga G
      · simp [γ, h]
      · simpa [γ, h] using (⟨_, hG o⟩ : ∃ G, (X o).IsFourCanonicalChart (e o) (la o) G)
  let extensionCandidates : ∀ o, Fin (2 * (8 * g - 8) ^ 2 + 2) → (X o).F := fun o =>
    Fin.append (iteratedCriticalValues (2 * (8 * g - 8) ^ 2)
      (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o)))) ![0, 1]
  let key : Ω → (Fin 2 ⊕ ExtendedGridPoint g d → ExtendedGridPoint g d) ×
      (Fin (2 * (8 * g - 8) ^ 2 + 2) → Fin (2 * (8 * g - 8) ^ 2 + 2) → Prop) :=
    fun o => (γ o, fun i j => extensionCandidates o i = extensionCandidates o j)
  refine exists_uniform_threshold_of_finite2 key (P := fun ρ o => (X o).size ≤ ρ * J o → (X o).hasControlledLatticePair (δ * J o))
    (fun ρ ρ' o _ hle hP hs => hP (hs.trans (mul_le_mul_of_nonneg_right hle (hJNonneg o)))) ?_
  rintro ⟨γ₀, finite_parameters_for_vanishing⟩
  by_cases hNonzero : ∃ o, key o = (γ₀, finite_parameters_for_vanishing)
  swap
  · exact ⟨1, one_pos, fun o ho => (hNonzero ⟨o, ho⟩).elim⟩
  obtain ⟨pt0, hZeroChart⟩ := hNonzero
  obtain ⟨r, first, hAbsBound⟩ := exists_equality_pattern_representatives finite_parameters_for_vanishing
  have hValZero3 : ∀ o, key o = (γ₀, finite_parameters_for_vanishing) → γ o = γ₀ := fun o ho => congrArg Prod.fst ho
  have hpat : ∀ o, key o = (γ₀, finite_parameters_for_vanishing) → ∀ i j, finite_parameters_for_vanishing i j ↔ extensionCandidates o i = extensionCandidates o j := fun o ho i j => by
    have h2 := congrArg Prod.snd ho
    simp only [key] at h2
    rw [← h2]
  have hR5 : 2 ≤ r := by
    obtain ⟨-, imported_bound_spec⟩ := hAbsBound _ (extensionCandidates pt0) (hpat pt0 hZeroChart)
    obtain ⟨k₀, hk₀⟩ := imported_bound_spec (Fin.natAdd _ 0)
    obtain ⟨k₁, hk₁⟩ := imported_bound_spec (Fin.natAdd _ 1)
    have hk : k₀ ≠ k₁ := fun h => by
      rw [h, hk₁] at hk₀
      simp [extensionCandidates] at hk₀
    by_contra hlt
    exact hk (Fin.ext (by have := k₀.2; have := k₁.2; omega))
  obtain ⟨coefficientSpace, _, wt, weight_pos3, sec, sectionWeight, inf, infWeight, β, basis, basisWeight, hComparison35, hBeta2, hVanish⟩ :=
    exists_weighted_basis_setup hg (Fin 2 ⊕ ExtendedGridPoint g d) Sum.inl r (2 * (8 * g - 8) ^ 2).factorial (Nat.factorial_pos _)
  let s : WeightedBasisSetup := ⟨⟨g, hg, Fin 2 ⊕ ExtendedGridPoint g d, Sum.inl, coefficientSpace, wt, weight_pos3, sec, sectionWeight, inf, infWeight⟩, β, basis,
    basisWeight⟩
  have hRecover : ∀ o : {o // key o = (γ₀, finite_parameters_for_vanishing)}, ∃ C : ChartFrameData (s := s) γ₀ (X o.1) (e o.1),
      C.π = iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o.1))) ∧
        C.a = fun k => extensionCandidates o.1 (first (Fin.cast hComparison35 k)) := by
    rintro ⟨o, ho⟩
    obtain ⟨hinj, imported_bound_spec⟩ := hAbsBound _ (extensionCandidates o) (hpat o ho)
    suffices H : ∀ γ', γ o = γ' → ∃ C : ChartFrameData (s := s) γ' (X o) (e o),
        C.π = iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o))) ∧
          C.a = fun k => extensionCandidates o (first (Fin.cast hComparison35 k)) from H γ₀ (hValZero3 o ho)
    rintro _ rfl
    refine Datum3.exists_chart_frame_of_critical_values (s := s) (γ o) (hγ o) (hG o) (hG' o) (hC o) (hS o) hBeta2 (hComparison35 ▸ hR5)
      (hinj.comp (Fin.cast_injective hComparison35)) (fun i => ?_) (fun l hl => ?_)
    · obtain ⟨k, hk⟩ := imported_bound_spec (Fin.castAdd 2 i)
      refine ⟨Fin.cast hComparison35.symm k, ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [hk]
      exact Fin.append_left _ _ i
    · obtain ⟨l₁, l₂, hfp, h₁, h₂⟩ := Datum3.exists_reduced_four_canonical_pair hg (hX o) (he o) hl
      refine ⟨Sum.inr l₁, Sum.inr l₂, ?_⟩
      simpa [γ, h₁, h₂] using hfp
  choose C hCompatA hCSpec using hRecover
  obtain ⟨frobeniusPower, -, -, hCoeffBound2⟩ := exists_uniform_monic_plane_equation (X := fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => X o.1)
    (J := fun o => J o.1) (e := fun o => e o.1) (la := γ₀ (Sum.inl 0)) hg (fun o => (he o.1).toIsHeightBoundedBasis)
    (fun o => by have h := hγ o.1 (Sum.inl 0); rw [hValZero3 o.1 o.2] at h; exact h)
  have hOrder7 : ∀ o : {o // key o = (γ₀, finite_parameters_for_vanishing)}, G o.1 = frobeniusPower.map (mapRingHom (heightControlledRing.value2 o)) := fun o => by
    have h' : (X o.1).IsFourCanonicalChart (e o.1) (γ o.1 (Sum.inl 0)) (G o.1) := hG o.1
    rw [hValZero3 o.1 o.2] at h'
    exact h'.plane_model.unique2 (hCoeffBound2 o).plane_model
  have hBc : ∀ i, (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} =>
      (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o.1))).coeff i) ∈
        heightControlledRing (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => (X o.1).F) (fun o => J o.1) := fun i => by
    convert heightControlledRing.pad_monic_coeff_mem (derivativeResultant2 (8 * g - 8) frobeniusPower) (2 * (8 * g - 8) ^ 2) i using 1
    funext o
    rw [hOrder7 o, derivative_resultant_map]
  obtain ⟨hFactor24, hvb⟩ := heightControlledRing.iterated_critical_coeffs_values_mem
    (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o.1)))
    (fun o => ((hG o.1).padded_resultant_monic_nat_degree hg).1) (fun o => ((hG o.1).padded_resultant_monic_nat_degree hg).2) hBc
  let V : BoundedDatumFamily s d {o // key o = (γ₀, finite_parameters_for_vanishing)} :=
    { exists_bounded_coeffs_det_ne_zero := γ₀
      X := fun o => X o.1
      J := fun o => J o.1
      e := fun o => e o.1
      C := C
      size_le := fun o => hIndexJ o.1
      admissible := fun o => he o.1
      coeffInt := fun i => by
        have h : (fun o => (C o).π.coeff i) = fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} =>
            (iteratedCriticalPolynomial (2 * (8 * g - 8) ^ 2) (padMonic (2 * (8 * g - 8) ^ 2) (derivativeResultant2 (8 * g - 8) (G o.1)))).coeff i :=
          funext fun o => by rw [hCompatA o]
        rw [h]
        exact hFactor24 i
      value_mem_filtration := fun k => by
        have h : (fun o => (C o).a k) = fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => extensionCandidates o.1 (first (Fin.cast hComparison35 k)) :=
          funext fun o => by rw [hCSpec o]
        rw [h]
        generalize first (Fin.cast hComparison35 k) = j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [extensionCandidates] using hvb i
        · fin_cases i
          · show (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => extensionCandidates o.1 (Fin.natAdd _ 0)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => extensionCandidates o.1 (Fin.natAdd _ 0)) = 0 from
              funext fun o => by simp [extensionCandidates]]
            exact zero_mem _
          · show (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => extensionCandidates o.1 (Fin.natAdd _ 1)) ∈ _
            rw [show (fun o : {o // key o = (γ₀, finite_parameters_for_vanishing)} => extensionCandidates o.1 (Fin.natAdd _ 1)) = 1 from
              funext fun o => by simp [extensionCandidates]]
            exact one_mem _ }
  obtain ⟨ρ, hρ, hV⟩ := h s rfl hVanish _ V
  exact ⟨ρ, hρ, fun o ho => hV ⟨o, ho⟩⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
