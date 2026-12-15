/- Reading edition
For a reduced basis family with bounded data and branch scaling data, constructs
chart-pair tables whose specializations are valid, compatible with each member, and have
size bounds at six jump iterations.
-/

module
public import P.Arithmetic.B.BoundedChartBranchDataConstruction
public import P.Arithmetic.J.JumpIterateCoefficientBounds
public import P.Arithmetic.C.ChartPairTableHeightBounds
import all P.Arithmetic.B.BranchScalingChartPairTables

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem ReducedBasisFamily.PolynomialSizeBound.exists_compatible_chart_pair_tables (hG : Good G) (hs : s.Admissible5) (hb : s.PolynomialSizeBound b) (hd : d ≤ b)
    {V : ReducedBasisFamily hT s d Ω} (hV : V.PolynomialSizeBound b) (c : ChartPairSelection s ψ φ) (hp : c.power = s.coverExponent) {δ : ℝ}
    (hδ : 0 < δ) (hDiffPos : δ ≤ 1) (F : ∀ o, (V.C o).BranchScalingData c (V.lam o) (δ * V.J o)) :
    ∃ t : ChartPairTables s ψ φ V.coefficientRing, ∀ o, (t.filtrationRingMap (V.value2 o)).Valid2 c ∧
      (V.C o).CompatibleScaledChartData c (V.f o) (F o).U (F o).q (t.filtrationRingMap (V.value2 o)) ∧
      (t.filtrationRingMap (V.value2 o)).base.PolynomialSizeBound (trivialSize _) (jump2^[6] G b) ∧
      (∀ p, ((t.filtrationRingMap (V.value2 o)).pair p).PolynomialSizeBound (trivialSize _) (jump2^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.filtrationRingMap (V.value2 o)).selectiveStack c (.inl p),
        (scaledHeightSize (V.X o).F (V.J o)).size z ≤ jump2^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.one_le_bound3 o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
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
  obtain ⟨e, hBasicOpenLe, hbAux10, hbq, hbLeX, he, exists_integer_log_deriv_relation⟩ := V.exists_bounded_chart_branch_data hG hs hb hU hq
  obtain ⟨cls, hFourK, hSmooth, hcan⟩ := V.exists_canonical_scaled_chart_tables he fun f => c.scale_transfer_props realMatrix qInv f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.genus2; omega
  have hUs : ∀ o, (scaledHeightSize (V.X o).F (V.J o)).size (V.value2 o e.U) ≤ b := fun o => by
    rw [hBasicOpenLe]
    exact ((F o).stack_and_matrix_size_bounds (hB o) (mul_le_of_le_one_left (hB1 o) hDiffPos)).1.trans h1
  choose P hP using fun p => hV.exists_selective_stack_data hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let scaleChain : φ → V.coefficientRing := fun f => if c.ε f = 0 then isJacobianMinorWitness else uInv
  let chooseInv : φ → V.coefficientRing := fun f => if c.ε f = 0 then uInv else isJacobianMinorWitness
  let ar : Fin s.β.r → V.coefficientRing := fun i => ⟨fun o => (V.C o).a i, V.value_mem_filtration i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.coefficientRing := fun f i j =>
    (ar j - ar i) * scaleChain f ^ c.raise f i j * chooseInv f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.coefficientRing := fun f i j =>
    scaleChain f * ⟨fun o => ((pt f i j).1 o)⁻¹, heightControlledRing.inv_mem_regularSubalgebra (pt f i j).2⟩
  set t : ChartPairTables s ψ φ V.coefficientRing := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.value2 o with hWitness
  have hOff2 : ∀ f, (t.filtrationRingMap v).small c f = v (scaleChain f) := fun f => by
    rw [ChartPairTables.small_map]
    show v (if c.ε f = 0 then e.U else e.invU) = v (if c.ε f = 0 then isJacobianMinorWitness else uInv)
    rw [hBasicOpenLe, hbAux10]
  have hinv : ∀ f, v (scaleChain f) * v (chooseInv f) = 1 := fun f => by
    show v (if c.ε f = 0 then isJacobianMinorWitness else uInv) * v (if c.ε f = 0 then uInv else isJacobianMinorWitness) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have hValInv2 : ∀ f, v (chooseInv f) = (v (scaleChain f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.value2 i) = (V.C o).a i := fun i => congrFun (he o).value i
  have hPoint4 : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (scaleChain f) ^ c.raise f i j * v (chooseInv f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * scaleChain f ^ c.raise f i j * chooseInv f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (scaleChain f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (scaleChain f * _) = _
    rw [map_mul]
    rfl
  have hFamilyAux8 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [hBasicOpenLe, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).valid_of_compatible_branch_data, hSmooth o c.toLineSelection, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (exists_integer_log_deriv_relation o).mono (hG.le_jump_iterate_of_le_count le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.pivotIndex2)) = v e.q ^ _
    rw [hFourK, hbq]
    simp [ChartPairSelection.scale_transfer_props]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.scale33 ^ _
    have hNonzero : i ≠ c.pivotIndex2 := by
      rintro rfl
      simp [PluricanonicalIndex.fourfoldDegree] at hi
    rw [hFourK, hbLeX]
    simp [ChartPairSelection.scale_transfer_props, hNonzero]
  · intro f i j hij
    rw [hOff2]
    show (v (e.value2 j) - v (e.value2 i)) * _ = _ * v (pt f i j)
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
  · show v e.U = _
    rw [hBasicOpenLe]
    rfl
  · show v e.invU = _
    rw [hbAux10]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.scale33 = _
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
    have hz' : z ∈ ((P p).filtrationRingMap v).selectiveStack (e.filtrationRingMap v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl hLabelBound (hFamilyAux8 l) z hz'
  · have hz' : z ∈ ((P p).filtrationRingMap v).selectiveStack (e.filtrationRingMap v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end ArithmeticCore.FrobeniusProjectiveFiltration
