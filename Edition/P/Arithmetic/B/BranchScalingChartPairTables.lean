/- Reading edition
Combines branch scaling bounds with a reduced basis family to construct chart pair tables
whose specializations are valid and compatible with the chosen frames.
-/

module
public import P.Arithmetic.B.BranchDifferenceScalingConditions
public import P.Arithmetic.R.ReducedFamilyBranchDataWithUnits
public import P.Arithmetic.I.IntegralityOfSelectiveStackElements
public import P.Arithmetic.C.ChartPairTableDescentAndUnits

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω ψ φ : Type}

theorem ChartPairSelection.map_scale_transfer (c : ChartPairSelection s ψ φ) {R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (q scale33 : R) (f : φ) (j : ExtendedBasisIndex s.σ.g) : g (c.scale_transfer_props q scale33 f j) = c.scale_transfer_props (g q) (g scale33) f j := by
  rcases j with i | (_ | _)
  · simp only [ChartPairSelection.scale_transfer_props]
    split_ifs <;> simp
  · simp [ChartPairSelection.scale_transfer_props]
  · simp [ChartPairSelection.scale_transfer_props]

private theorem ChartFrameData.BranchScalingData.log_q_le2 {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
    {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {c : ChartPairSelection s ψ φ}
    {lam : WeightedBasisIndex s.σ.g → ℝ} {B : ℝ} (F : C.BranchScalingData c lam B) :
    Real.log (F.q : ℝ) ≤ B := by
  have hg : 1 ≤ 8 * (8 * s.σ.g - 8) := by have := s.σ.two_le; omega
  have hq : (2 : ℝ) ≤ F.q := by exact_mod_cast F.hqGe3
  have h0 : 0 ≤ Real.log (F.q : ℝ) := Real.log_nonneg (by linarith)
  have h1 := Real.log_le_log (by positivity) F.pow_le
  rw [Real.log_pow, Real.log_exp] at h1
  have h2 : (1 : ℝ) ≤ ((8 * (8 * s.σ.g - 8) : ℕ) : ℝ) := by exact_mod_cast hg
  nlinarith

private theorem ChartFrameData.BranchScalingData.log_U_le {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
    {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {c : ChartPairSelection s ψ φ}
    {lam : WeightedBasisIndex s.σ.g → ℝ} {B : ℝ} (F : C.BranchScalingData c lam B) (hB : 0 ≤ B) :
    Real.log (F.U : ℝ) ≤ B := by
  have hU : (2 : ℝ) ≤ F.U := by exact_mod_cast F.hUGe3
  have h0 : 0 ≤ Real.log (F.U : ℝ) := Real.log_nonneg (by linarith)
  have h1 := F.auxiliary_structure_of_components
  have h2 : 0 ≤ B / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) := by positivity
  linarith [F.log_q_le2]

theorem ReducedBasisFamily.exists_compatible_chart_pair_tables (hs : s.Admissible5) (V : ReducedBasisFamily hT s d Ω) (c : ChartPairSelection s ψ φ)
    (hp : c.power = s.coverExponent) {δ : ℝ} (hδ : 0 < δ) (F : ∀ o, (V.C o).BranchScalingData c (V.lam o) (δ * V.J o)) :
    ∃ t : ChartPairTables s ψ φ V.coefficientRing, ∀ o, (t.filtrationRingMap (V.value2 o)).Valid2 c ∧
      (V.C o).CompatibleScaledChartData c (V.f o) (F o).U (F o).q (t.filtrationRingMap (V.value2 o)) := by
  classical
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (zero_le_one.trans (V.one_le_bound3 o))
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let isJacobianMinorWitness : V.coefficientRing := ⟨fun o => ((F o).U : (V.X o).F),
    heightControlledRing.nat_cast_mem_of_log_le (fun o => (F o).U) δ fun o => ((F o).log_U_le (hB o)).trans (hmax o)⟩
  let uInv : V.coefficientRing := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, heightControlledRing.inv_mem_regularSubalgebra isJacobianMinorWitness.2⟩
  let realMatrix : V.coefficientRing := ⟨fun o => ((F o).q : (V.X o).F),
    heightControlledRing.nat_cast_mem_of_log_le (fun o => (F o).q) δ fun o => (F o).log_q_le2.trans (hmax o)⟩
  let qInv : V.coefficientRing := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, heightControlledRing.inv_mem_regularSubalgebra realMatrix.2⟩
  have hU : isJacobianMinorWitness * uInv = 1 := heightControlledRing.values_jointly_detect_zero.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).hUGe3; omega))
  have hq : realMatrix * qInv = 1 := heightControlledRing.values_jointly_detect_zero.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).hqGe3; omega))
  obtain ⟨b, hBasicOpenLe, hbAux10, hbq, hbLeX, hb⟩ := V.exists_branch_data_with_units hs hU hq
  obtain ⟨cls, hFourK, hSmooth, hcan⟩ := V.exists_canonical_scaled_chart_tables hb fun f => c.scale_transfer_props realMatrix qInv f
  choose P hP using fun p => V.exists_selective_stack_data hb (c.first p) (c.second p) fun o => (F o).used p
  let scaleChain : φ → V.coefficientRing := fun f => if c.ε f = 0 then isJacobianMinorWitness else uInv
  let chooseInv : φ → V.coefficientRing := fun f => if c.ε f = 0 then uInv else isJacobianMinorWitness
  let ar : Fin s.β.r → V.coefficientRing := fun i => ⟨fun o => (V.C o).a i, V.value_mem_filtration i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.coefficientRing := fun f i j =>
    (ar j - ar i) * scaleChain f ^ c.raise f i j * chooseInv f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.coefficientRing := fun f i j =>
    scaleChain f * ⟨fun o => ((pt f i j).1 o)⁻¹, heightControlledRing.inv_mem_regularSubalgebra (pt f i j).2⟩
  set t : ChartPairTables s ψ φ V.coefficientRing := ⟨b, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.value2 o with hWitness
  have hOff2 : ∀ f, (t.filtrationRingMap v).small c f = v (scaleChain f) := fun f => by
    rw [ChartPairTables.small_map]
    show v (if c.ε f = 0 then b.U else b.invU) = v (if c.ε f = 0 then isJacobianMinorWitness else uInv)
    rw [hBasicOpenLe, hbAux10]
  have hinv : ∀ f, v (scaleChain f) * v (chooseInv f) = 1 := fun f => by
    show v (if c.ε f = 0 then isJacobianMinorWitness else uInv) * v (if c.ε f = 0 then uInv else isJacobianMinorWitness) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have hValInv2 : ∀ f, v (chooseInv f) = (v (scaleChain f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (b.value2 i) = (V.C o).a i := fun i => congrFun (hb o).value i
  have hPoint4 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (scaleChain f) ^ c.raise f i j * v (chooseInv f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * scaleChain f ^ c.raise f i j * chooseInv f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (scaleChain f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (scaleChain f * _) = _
    rw [map_mul]
    rfl
  have hFamilyAux8 : ∀ l, FinitePlace.mk l (v b.U) ≤ 1 := fun l => by
    rw [hBasicOpenLe, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(hb o).valid_of_compatible_branch_data, hSmooth o c.toLineSelection, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hb o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.pivotIndex2)) = v b.q ^ _
    rw [hFourK, hbq]
    simp [ChartPairSelection.scale_transfer_props]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v b.scale33 ^ _
    have hNonzero : i ≠ c.pivotIndex2 := by
      rintro rfl
      simp [PluricanonicalIndex.fourfoldDegree] at hi
    rw [hFourK, hbLeX]
    simp [ChartPairSelection.scale_transfer_props, hNonzero]
  · intro f i j hij
    rw [hOff2]
    show (v (b.value2 j) - v (b.value2 i)) * _ = _ * v (pt f i j)
    rw [hva, hva, hPoint4]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (scaleChain f) ^ c.raise f i j * (v (scaleChain f) * v (chooseInv f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [hOff2]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (scaleChain f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (chooseInv f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have hNonzero : v (pt f i j) ≠ 0 := by
      rw [hPoint4]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ hNonzero, mul_one]
  · show v b.U = _
    rw [hBasicOpenLe]
    rfl
  · show v b.invU = _
    rw [hbAux10]
    rfl
  · show v b.q = _
    rw [hbq]
    rfl
  · show v b.scale33 = _
    rw [hbLeX]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.map_scale_transfer] at h
    exact h
  · intro f i j
    rw [hOff2]
    show v (pt f i j) = _
    rw [hPoint4, rescaleByPowers, div_eq_mul_inv, hValInv2, inv_pow]
  · intro f i j
    rw [hOff2]
    show v (cp f i j) = v (scaleChain f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl hLabelBound z hz
    have hz' : z ∈ ((P p).filtrationRingMap v).selectiveStack (b.filtrationRingMap v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2 l hl hLabelBound (hFamilyAux8 l) z hz'

end ArithmeticCore.FrobeniusProjectiveFiltration
