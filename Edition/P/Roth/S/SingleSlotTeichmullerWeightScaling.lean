/- Reading edition
Relates Teichmüller scaling exponents to Witt monomial weights and uses scaling in one
slot to derive a weight bound for derivatives after matrix substitution.
-/

module
public import P.Roth.W.WittMatrixActionVanishingStatements
public import P.Roth.W.WittScalingAndTwistedDerivativeBounds
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import P.CoordinateModels.W.WittAdditionPullbackVariables
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def weightedSlotDegree (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => s v.1.1 * p ^ v.1.2) a

abbrev WittCoordinatePolynomialRing (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (CoordPolynomial K fun _ : Fin N => m + 1)

abbrev ExtendedWittCoordinatePolynomial (K : Type) [Field K] (m N : ℕ) : Type :=
    CoordPolynomial (WittCoordinatePolynomialRing K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def singleSlotTwistFamily (m N : ℕ) (j : Fin N) : CoordinateFamily p (Fin N) (WittCoordinatePolynomialRing K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : WittCoordinatePolynomialRing K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N => m + 1) →ₐ[K] WittCoordinatePolynomialRing K m N) :
      (CoordPolynomial K fun _ : Fin N => m + 1) →+* WittCoordinatePolynomialRing K m N) (wittVariables p (fun _ : Fin N => m + 1) K) l

theorem ev_teichmuller_pow_mul_monomial_one {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (τ : B) (s : ι → ℕ) (V : CoordinateFamily p ι B) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ weightedSlotDegree p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [weightedSlotDegree]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : CoordPolynomial K dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    have hw : weightedSlotDegree p s (a + b) = weightedSlotDegree p s a + weightedSlotDegree p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, ev_X]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, WittAuxiliary.teichmuller_mul_coeff2]
    simp only [weightedSlotDegree, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem ev_witt_variables_monomial_one3 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : WittMultiIndex dep) :
    ev K dep (wittVariables p dep B) (monomial a 1 : CoordPolynomial K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : CoordPolynomial K dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : CoordPolynomial B dep) = monomial a 1 * monomial b 1 := by rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, ev_X, AdditionPullback.witt_variable_coeff_of_lt]

theorem cast_slot_weight_eq_index_weight_mul_pow {ι : Type} {m : ℕ} (s : ι → ℕ) (a : WittMultiIndex fun _ : ι => m + 1) :
    (weightedSlotDegree p s a : ℝ) = indexWeight p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [weightedSlotDegree, indexWeight]
  | add a b ha hb =>
    have h1 : weightedSlotDegree p s (a + b) = weightedSlotDegree p s a + weightedSlotDegree p s b := map_add _ _ _
    have h2 : indexWeight p (fun l => (s l : ℝ)) (a + b) = indexWeight p (fun l => (s l : ℝ)) a + indexWeight p (fun l => (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [weightedSlotDegree, indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, coordWeight]
    push_cast
    field_simp
    ring

theorem ev_single_slot_twist_monomial {m N : ℕ} (j : Fin N) (b : WittMultiIndex fun _ : Fin N => m + 1) (r : K) :
    ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) b := by
  have h1 : (monomial b r : CoordPolynomial K fun _ : Fin N => m + 1) = C r * monomial b 1 := by rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N =>
            m + 1) →ₐ[K] WittCoordinatePolynomialRing K m N) :
          (CoordPolynomial K fun _ : Fin N => m + 1) →+* WittCoordinatePolynomialRing K m N) (wittVariables p (fun _ :
              Fin N => m + 1) K)) (monomial b 1) :=
    ev_teichmuller_pow_mul_monomial_one _ _ _ _
  have h3 : ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (C r) = algebraMap K (WittCoordinatePolynomialRing K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← ev_map_eq, ev_witt_variables, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem coeff_ev_single_slot_twist {m N : ℕ} (j : Fin N) (R : CoordPolynomial K fun _ : Fin N => m + 1)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) R)
      (weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [ev_single_slot_twist_monomial, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem derivative_preserves_lower_weight : MatrixDerivativeWeightLoss := by
  intro p _ K _ _ N m squareSite P δ c hAux hP I hI j
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hsj : (fun l => ((Pi.single j 1 : Fin N → ℕ) l : ℝ)) = indicatorWeight2 {j} := by
    funext l
    simp only [indicatorWeight2, Finset.mem_singleton, Pi.single_apply]
    split_ifs <;> simp
  have h1f : (fun _ : Fin N => ((1 : ℕ) : ℝ)) = 1 := by
    funext l
    simp
  set k := ⌈δ * (p : ℝ) ^ m⌉₊ with hk
  set ι₂ : WittCoordinatePolynomialRing K m N →ₐ[K] ExtendedWittCoordinatePolynomial K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have hIotaEqC : ∀ b, ι₂ b = C b := fun b => rfl
  set baseVar : ExtendedWittCoordinatePolynomial K m N := C Polynomial.X with hTMem
  set τ : WittVector p (ExtendedWittCoordinatePolynomial K m N) := WittVector.teichmuller p baseVar with hτ
  set hxField : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) :=
    CoordinateFamily.map (ι₂ : WittCoordinatePolynomialRing K m N →+* ExtendedWittCoordinatePolynomial K m N)
        (singleSlotTwistFamily (p := p) (K := K) m N j) with hxE
  set wittMatrix : Matrix (Fin N) (Fin N) (WittVector p (ExtendedWittCoordinatePolynomial K m N)) :=
    squareSite.map (WittVector.map (algebraMap K (ExtendedWittCoordinatePolynomial K m N))) with hCBound2
  set ε : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) := wittVariables p (fun _ : Fin N =>
      m + 1) (WittCoordinatePolynomialRing K m N) with hε
  set ε' : Fin N → WittVector p (ExtendedWittCoordinatePolynomial K m N) := Matrix.mulVec wittMatrix⁻¹ ε with hε'
  set η : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) := fun l => τ * ε l with hη
  set evalFamily : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) :=
    CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) hxField : (CoordPolynomial K fun _ : Fin N =>
        m + 1) →+* ExtendedWittCoordinatePolynomial K m N)
      (matrixWittFamily p K m N squareSite) with hNormLe6
  set V : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) := fun l =>
    WittVector.map (ι₂ : WittCoordinatePolynomialRing K m N →+* ExtendedWittCoordinatePolynomial K m N)
        (CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N =>
            m + 1) →ₐ[K] WittCoordinatePolynomialRing K m N) :
          (CoordPolynomial K fun _ : Fin N => m + 1) →+* WittCoordinatePolynomialRing K m N) (wittVariables p (fun _ :
              Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : CoordinateFamily p (Fin N) (ExtendedWittCoordinatePolynomial K m N) := fun l => τ ^ (Pi.single j 1 : Fin N → ℕ) l * V l with hW
  have hWx : ∀ l, W l = hxField l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, CoordinateFamily.map, singleSlotTwistFamily, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, hIotaEqC, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit wittMatrix.det := by
    have h : wittMatrix.det = WittVector.map (algebraMap K (ExtendedWittCoordinatePolynomial K m N)) squareSite.det :=
        (RingHom.map_det _ squareSite).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hAux).map _
  have hinv : ∀ i, ∑ j', wittMatrix i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec wittMatrix ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hTruncateEq : ∀ i, WittVector.truncate (m + 1)
      (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) W : (CoordPolynomial K fun _ : Fin N =>
          m + 1) →+* ExtendedWittCoordinatePolynomial K m N)
        (matrixWittFamily p K m N squareSite) i) = WittVector.truncate (m + 1) ((evalFamily + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, hNormLe6, truncate_eval_matrix_action_family, truncate_eval_matrix_action_family, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [hCBound2, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (matrixWittFamily p K m N squareSite) P) = ev K (fun _ : Fin N => m + 1) (evalFamily + η) P := by
    rw [ev_map_eq]
    exact DFunLike.congr_fun (ev_eq_of_truncate_eq hTruncateEq) P
  have hEvalMemSpan : ev K _ W (ev K _ (matrixWittFamily p K m N squareSite) P) ∈ Ideal.span {baseVar ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N squareSite) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ indexWeight p (indicatorWeight2 {j}) a := by
        have h := hP j
        rw [weightAtLeast, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := cast_slot_weight_eq_index_weight_mul_pow (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have hW7 : ev K _ W (monomial a 1) = baseVar ^ weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) a * ev K _ V (monomial a 1) :=
      ev_teichmuller_pow_mul_monomial_one baseVar _ V a
    rw [show (monomial a (Q.coeff a) : CoordPolynomial K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, hW7, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have hDerivativeTermEq : ∀ J, ev K (fun _ : Fin N => m + 1) evalFamily (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (ev K _ (matrixWittFamily p K m N squareSite) (D p K J P)) *
        Polynomial.X ^ weightedSlotDegree p (fun _ : Fin N => 1) J) := by
    intro J
    have hEtaLe : ev K _ η (monomial J 1) = baseVar ^ weightedSlotDegree p (fun _ : Fin N => 1) J * ev K _ ε (monomial J 1) := by
      have h := ev_teichmuller_pow_mul_monomial_one (p := p) (K := K) baseVar (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [hNormLe6, ← ev_map_eq, hxE, ← ev_map_eq, hEtaLe, hε, ev_witt_variables_monomial_one3, hIotaEqC, hTMem,
        ← C_pow, ← mul_assoc, ← C_mul,
      C_mul_monomial, mul_one]
  have hEvalAddCoeff : (ev K (fun _ : Fin N => m + 1) (evalFamily + η) P).coeff I =
      ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (ev K _ (matrixWittFamily p K m N squareSite) (D p K I P)) *
        Polynomial.X ^ weightedSlotDegree p (fun _ : Fin N => 1) I := by
    rw [ev_add_taylor evalFamily η P (Finset.subset_insert I _), coeff_sum]
    simp only [hDerivativeTermEq, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, hFactorEq⟩ := Ideal.mem_span_singleton.1 (hG ▸ hEvalMemSpan)
  have hCoeffAux5 : ev K _ (singleSlotTwistFamily (p := p) (K := K) m N j) (ev K _ (matrixWittFamily p K m N squareSite) (D p K I P)) *
      Polynomial.X ^ weightedSlotDegree p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← hEvalAddCoeff, hFactorEq, hTMem, ← C_pow, coeff_C_mul]
  rw [weightAtLeast, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (matrixWittFamily p K m N squareSite) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1 (Finset.mem_coe.1 ha)
  have hkBound6 : k ≤ weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) a + weightedSlotDegree p (fun _ : Fin N => 1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (weightedSlotDegree p (Pi.single j 1 : Fin N → ℕ) a + weightedSlotDegree p (fun _ : Fin N => 1) I)) hCoeffAux5
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← coeff_ev_single_slot_twist (p := p) j, h]
    simp
  have h3 := cast_slot_weight_eq_index_weight_mul_pow (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := cast_slot_weight_eq_index_weight_mul_pow (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have hKLeScaledWeight : (k : ℝ) ≤ (indexWeight p (indicatorWeight2 {j}) a + indexWeight p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hkBound6
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ indexWeight p (indicatorWeight2 {j}) a + indexWeight p 1 I := le_of_mul_le_mul_right (h5.trans hKLeScaledWeight) hp
  change δ - c ≤ indexWeight p (indicatorWeight2 {j}) a
  linarith

end ArithmeticCore.Roth2.Subspace2
