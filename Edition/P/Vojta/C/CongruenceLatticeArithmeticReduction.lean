/- Reading edition
Combines logarithmic height estimates, small residue representatives and lattice
independence to obtain small independent congruent rows over a number field.
-/

module
public import P.Vojta.M.MinpolyQuotientCoefficientRelations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets
open NumberField Module Polynomial
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

variable {F : Type} [Field F] [NumberField F]

def powerBasisSum {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem power_basis_sum_apply {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    powerBasisSum θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def congruenceLattice {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem mem_congruence_lattice_iff {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ congruenceLattice y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold congruenceLattice
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem logHeight_le_of_abs_le_exp {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : integerLogHeight n ≤ E := by
  have := integer_log_height_le_log_of_abs_le2 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (additionLawsExistIff : HouseBoundsStatement)
include additionLawsExistIff

theorem logHouse_le_mul2 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : logHouse x ≤ logHouse ((w : 𝓞 F) * x) := by
  have h0 := logHouse_nonneg2 additionLawsExistIff ((w : 𝓞 F) * x)
  rw [log_house_le_iff_infinite_place_le_exp2 additionLawsExistIff x h0]
  intro σ
  have h1 := (log_house_le_iff_infinite_place_le_exp2 additionLawsExistIff ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem log_house_power_basis_sum_le {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : logHouse (powerBasisSum θ m i) ≤ E + d * logHouse θ + d := by
  rw [power_basis_sum_apply]
  have hHouseNonneg5 := logHouse_nonneg2 additionLawsExistIff θ
  have hValLe7 : ∀ a ∈ (Finset.univ : Finset (Fin d)), logHouse (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * logHouse θ := by
    intro a _
    have h1 := log_house_zsmul_le additionLawsExistIff (m (i, a)) (θ ^ (a : ℕ))
    have h2 := logHeight_le_of_abs_le_exp hE (hm a)
    have h3 := log_house_pow_le5 additionLawsExistIff θ a
    have h4 : (a : ℝ) * logHouse θ ≤ d * logHouse θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) hHouseNonneg5
    linarith
  have hnn : 0 ≤ E + d * logHouse θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hHouseNonneg5
    linarith
  have h := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ hnn hValLe7
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem log_house_horner_tail_le {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : IntegralGeneratorData F d θ f Δ co) (a : ℕ) : logHouse (hornerTail f θ a) ≤ (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + d := by
  unfold hornerTail
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 additionLawsExistIff
  have hθ : logHouse θ ≤ importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F := hT.hθ
  have hHouseNonneg5 := logHouse_nonneg2 additionLawsExistIff θ
  have hValLe7 : ∀ i ∈ Finset.range (f.natDegree - a),
      logHouse (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F := by
    intro i hi
    rw [Finset.mem_range, hT.natDegree_eq2] at hi
    have h1 := log_house_zsmul_le additionLawsExistIff (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : integerLogHeight (f.coeff (a + 1 + i)) ≤ importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F := hT.coeffHeight4 (a + 1 + i)
    have h3 := log_house_pow_le5 additionLawsExistIff θ i
    have h4 : (i : ℝ) * logHouse θ ≤ d * (importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ hHouseNonneg5 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := log_house_sum_le_add_card additionLawsExistIff _ _ hnn hValLe7
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq2]; exact_mod_cast Nat.sub_le d a
  linarith

theorem comap_congruence_lattice_is_box_dense {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : IntegralGeneratorData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, logHouse (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) < w)
    (hLogBound51 : Real.log B + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, logHouse (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    UniformSelection.Core.IsBoxDense ((congruenceLattice y w).comap (powerBasisSum (d := d) θ)) w B := by
  classical
  intro l hl hlSpec
  have hD : 1 ≤ onePlusLogAbsDiscriminant F := one_le_lD2 additionLawsExistIff
  have hθ : logHouse θ ≤ importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F := hT.hθ
  have hHouseNonneg5 := logHouse_nonneg2 additionLawsExistIff θ
  have hBGe : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hSumZero : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (congruenceLattice y w).comap (powerBasisSum (d := d) θ) := by
      rw [AddSubgroup.mem_comap, mem_congruence_lattice_iff]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [power_basis_sum_apply, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have hDvd := hlSpec _ hmem
    apply Int.eq_zero_of_abs_lt_dvd hDvd
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) := by
      intro p
      refine (abs_le_exp_integer_log_height2 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : integerLogHeight (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ logHouse (θ ^ (j : ℕ) * y p.1) + importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F :=
        hT.heightBound3 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := log_house_mul_le7 additionLawsExistIff (θ ^ (j : ℕ)) (y p.1)
      have h3 := log_house_pow_le5 additionLawsExistIff θ j
      have h4 : (j : ℝ) * logHouse θ ≤ d * (importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ hHouseNonneg5 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨hSumRel, hPowNe⟩ := basis_coord_bound hT y l hSumZero
  by_contra hLowerBound
  apply hPowNe hLowerBound
  apply hrel _ _ hSumRel
  intro i
  have hValLe7 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      logHouse (l (i, a) • hornerTail f θ a) ≤ Real.log B + ((d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + d) := by
    intro a _
    have h1 := log_house_zsmul_le additionLawsExistIff (l (i, a)) (hornerTail f θ a)
    have h2 : integerLogHeight (l (i, a)) ≤ Real.log B := integer_log_height_le_log_of_abs_le2 hBGe (by exact_mod_cast hl (i, a))
    have h3 := log_house_horner_tail_le additionLawsExistIff hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + d) := by
    have h1 := Real.log_nonneg hBGe
    have h2 : 0 ≤ (d + 1) * (importedPrimitiveElementConstant d : ℝ) * onePlusLogAbsDiscriminant F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := log_house_sum_le_add_card additionLawsExistIff Finset.univ _ hnn hValLe7
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem exists_nonzero_det_power_basis_sum {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (hWitness : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => powerBasisSum θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hPhiQ : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [hPhiQ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr hWitness
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have hSpanTop : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have hMemSpan : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [hSpanTop]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, hSpanEq, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, hSpanEq]
    intro z _
    exact hMemSpan z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have hLinIndep : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp hLinIndep
  have hDetUnit := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hMatrixEq4 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => powerBasisSum θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, power_basis_sum_apply, map_sum,
      map_pow, r, hPhiQ, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply hDetUnit.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => powerBasisSum θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, hMatrixEq4] at h1
  exact h1

theorem small_independent_rows_of_residue (additionLawsExistIff : HouseBoundsStatement) (indep : UniformSelection.Core.latticeIndependence)
    (residue : smallResidueRepresentative) : smallIndependentCongruentRows := by
  intro d μ _ _
  classical
  obtain ⟨residueConst, hResidue⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (importedPrimitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hOneLe2
  set cPlus : ℝ := max residueConst 0 with hC2Def
  refine ⟨C1 + d * K + 3 * M + 2 * d + cPlus + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + cPlus + 3 with hC
  set D : ℝ := onePlusLogAbsDiscriminant F with hDDef
  have hD : 1 ≤ D := one_le_lD2 additionLawsExistIff
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCoeffNonneg : 0 ≤ cPlus := le_max_right _ _
  have hLeNonnegCoeff : residueConst ≤ cPlus := le_max_left _ _
  have hSumLeCOneMulD : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hOneLe2]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have hC1D : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have hCDExpand : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + cPlus * D + 3 * D := by rw [hC]; ring
  have hMLeMulD : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hMNonneg hD
  have hdLe : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hDCastNonneg hD
  have hDKDNonneg : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hDCastNonneg hK0) (by linarith)
  have hCoeffMulDLe : residueConst * D ≤ cPlus * D := mul_le_mul_of_nonneg_right hLeNonnegCoeff (by linarith)
  have hCoeffMulDNonneg : 0 ≤ cPlus * D := mul_nonneg hCoeffNonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hYNonneg : 0 ≤ Y := (logHouse_nonneg2 additionLawsExistIff (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have hOneLeWReal : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hExpLogW : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLogHouseW : logHouse (w : 𝓞 F) = Real.log w := by
    have := logHouse_intCast additionLawsExistIff (F := F) (w : ℤ)
    rwa [Int.cast_natCast, integer_log_height_nat_cast_of_pos2 hw1] at this
  have hLogWNonneg : 0 ≤ Real.log w := Real.log_nonneg hOneLeWReal
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBDef
  rcases Nat.eq_zero_or_pos B with hB0 | hBPos
  ·
    have hLLtCOneMulD : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hEq22 : b = i
        · simp [hEq22]
        · simp [hEq22, Matrix.diagonal_apply_ne _ hEq22]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hEq22 : b = i
        · rw [if_pos hEq22, zero_mul, zero_add, mul_one, hLogHouseW]
          linarith
        · rw [if_neg hEq22, zero_mul, zero_add, mul_zero, log_house_zero additionLawsExistIff]
          linarith
      · rw [log_house_zero additionLawsExistIff]
        linarith
      · by_cases hEq22 : b = i
        · rw [if_pos hEq22, log_house_one5 additionLawsExistIff]
          linarith
        · rw [if_neg hEq22, log_house_zero additionLawsExistIff]
          linarith
  have hB1 : 1 ≤ B := hBPos
  have hBGe : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBLeExp : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpLtBAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBUpper : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBLeExp
  obtain ⟨θ, f, Δ, co, hT⟩ := exists_integral_generator_data F d hd
  have hθ : logHouse θ ≤ K * D := hT.hθ
  have hHouseNonneg5 := logHouse_nonneg2 additionLawsExistIff θ
  have hind := BezoutDenominator.powers_independent_rat_of_int d θ hT.indep
  have hLogBound51 : Real.log B + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBLeExp (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * importedPrimitiveElementConstant d * onePlusLogAbsDiscriminant F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpLogW
  have hRelationBound := comap_congruence_lattice_is_box_dense additionLawsExistIff hT y w B hB1 hY hsize hLogBound51 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (congruenceLattice y w).comap (powerBasisSum (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mem_congruence_lattice_iff]
    refine ⟨0, powerBasisSum θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, power_basis_sum_apply, power_basis_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hvMem, hDetAux4, hvAlgOfSize⟩ := indep (μ × Fin d) ((congruenceLattice y w).comap (powerBasisSum (d := d) θ)) w B
    (by omega) (by omega) hU hRelationBound
  rw [← hM] at hvAlgOfSize
  obtain ⟨e, he⟩ := exists_nonzero_det_power_basis_sum hind hd v hDetAux4
  have hDecomp : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = powerBasisSum θ (v (e k)) i := by
    intro k
    have := hvMem (e k)
    rwa [AddSubgroup.mem_comap, mem_congruence_lattice_iff] at this
  choose P U hP using hDecomp
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ logHouse t ≤ integerLogHeight (w : ℤ) + residueConst * D :=
    fun k => hResidue F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hTSpec3 hTProp5 using hres
  choose Q hQ using hTSpec3
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = powerBasisSum θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hVAbsBound : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hvAlgOfSize (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have hTwoMAddOneLeExp : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have hExpLeTwoB : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have hExpMulULe := mul_le_mul_of_nonneg_right hExpLeTwoB hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have hMLeScaledM : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hMNonneg h5
      have hExpMulBNonneg : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right hTwoMAddOneLeExp hExpMulBNonneg
      have hScaledSumExpand : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have hExpMulAssoc : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [hExpMulAssoc]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [hExpLogW]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have hCoordLogBound : ∀ k i, logHouse (powerBasisSum θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hExponentNonneg : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := log_house_power_basis_sum_le additionLawsExistIff θ (v (e k)) i hExponentNonneg (fun a => hVAbsBound k (i, a))
    have h2 : (d : ℝ) * logHouse θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hDCastNonneg
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hMatrixEq4 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => powerBasisSum θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hMatrixEq4]
    exact he
  · intro k i
    have hLogHouseT : logHouse (T k) ≤ Real.log w + residueConst * D := by
      have := hTProp5 k
      rwa [integer_log_height_nat_cast_of_pos2 hw1] at this
    have hLogHouseTY : logHouse (T k * y i) ≤ Real.log w + residueConst * D + Y := by
      linarith [log_house_mul_le7 additionLawsExistIff (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hCoordLogBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := logHouse_le_mul2 additionLawsExistIff hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = powerBasisSum θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := log_house_add_le3 additionLawsExistIff (powerBasisSum θ (v (e k)) i) (-(T k * y i))
      rw [log_house_neg3 additionLawsExistIff] at h1
      have h2 := hCoordLogBound k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (logHouse (powerBasisSum θ (v (e k)) i)) (logHouse (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + residueConst * D + Y) := max_le_max h2 hLogHouseTY
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + residueConst * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + residueConst * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end ArithmeticCore.V.QuotientClosure.FiniteSIntegralMatrixCosets

namespace ArithmeticCore.V.QuotientClosure
open FiniteSIntegralMatrixCosets

theorem lattice_arithmetic_reduction : latticeArithmeticReduction := fun additionLawsExistIff indep =>
  ⟨smallResidueRep_of_houseBounds additionLawsExistIff, small_independent_rows_of_residue additionLawsExistIff indep (smallResidueRep_of_houseBounds additionLawsExistIff)⟩

end ArithmeticCore.V.QuotientClosure
