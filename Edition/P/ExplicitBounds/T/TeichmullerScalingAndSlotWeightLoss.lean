/- Reading edition
Tracks monomial exponents under Teichmüller scaling of one Witt slot and uses polynomial
coefficient extraction to bound the loss of slot weight under differentiation.
-/

import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingSpecs
import P.ExplicitBounds.W.WittScalingAndDerivativeWeightBounds
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def teichmullerExponent (p : ℕ) {ι : Type} {dep : ι → ℕ} (s : ι → ℕ) (a : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => s v.1.1 * p ^ v.1.2) a

abbrev ScalingPolynomial (K : Type) [Field K] (m N : ℕ) : Type := Polynomial (CoordPolynomial K fun _ : Fin N => m + 1)

abbrev ScalingCoordinatePolynomial (K : Type) [Field K] (m N : ℕ) : Type :=
    CoordPolynomial (ScalingPolynomial K m N) fun _ : Fin N => m + 1

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def singleSlotScaledVariables (m N : ℕ) (j : Fin N) : CoordinateFamily p (Fin N) (ScalingPolynomial K m N) := fun l =>
  WittVector.teichmuller p (Polynomial.X : ScalingPolynomial K m N) ^ (Pi.single j 1 : Fin N → ℕ) l *
    CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N => m + 1) →ₐ[K] ScalingPolynomial K m N) :
      (CoordPolynomial K fun _ : Fin N => m + 1) →+* ScalingPolynomial K m N) (wittVariables p (fun _ : Fin N => m + 1) K) l

theorem eval_teichmuller_scaled_monomial2 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (τ : B) (s : ι → ℕ) (V : CoordinateFamily p ι B) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p τ ^ s l * V l) (monomial a 1) =
      τ ^ teichmullerExponent p s a * ev K dep V (monomial a 1) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [teichmullerExponent]
  | add a b ha hb =>
    have h : (monomial (a + b) 1 : CoordPolynomial K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have hw : teichmullerExponent p s (a + b) = teichmullerExponent p s a + teichmullerExponent p s b := map_add _ _ _
    rw [h, map_mul, map_mul, ha, hb, hw, pow_add]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial]
    simp only [map_pow, ev_X]
    rw [show WittVector.teichmuller p τ ^ s v.1.1 = WittVector.teichmuller p (τ ^ s v.1.1) from
      (map_pow _ _ _).symm, WittAuxiliary.teichmuller_mul_coeff2]
    simp only [teichmullerExponent, Finsupp.weight_single, smul_eq_mul]
    ring

omit [Fact p.Prime] in
theorem eval_wittVariables_monomial_one {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (a : WittMultiIndex
    dep) :
    ev K dep (wittVariables p dep B) (monomial a 1 : CoordPolynomial K dep) = monomial a 1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : CoordPolynomial K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    have h : (monomial (a + b) 1 : CoordPolynomial B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul_monomial, one_mul]
    rw [hK, h, map_mul, ha, hb]
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_pow, ev_X, AdditionPullback.witt_variable_coeff_of_lt]

theorem teichmullerExponent_eq_scaled_weight {ι : Type} {m : ℕ} (s : ι → ℕ) (a : WittMultiIndex fun _ : ι => m + 1) :
    (teichmullerExponent p s a : ℝ) = indexWeight p (fun l => (s l : ℝ)) a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [teichmullerExponent, indexWeight]
  | add a b ha hb =>
    have h1 : teichmullerExponent p s (a + b) = teichmullerExponent p s a + teichmullerExponent p s b := map_add _ _ _
    have h2 : indexWeight p (fun l => (s l : ℝ)) (a + b) = indexWeight p (fun l => (s l : ℝ)) a + indexWeight p (fun l =>
        (s l : ℝ)) b :=
      map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [teichmullerExponent, indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, coordWeight]
    push_cast
    field_simp
    ring

theorem eval_singleSlotScaled_monomial {m N : ℕ} (j : Fin N) (b : WittMultiIndex fun _ : Fin N => m + 1) (r : K) :
    ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (monomial b r) =
      Polynomial.C (monomial b r) * Polynomial.X ^ teichmullerExponent p (Pi.single j 1 : Fin N →
          ℕ) b := by
  have h1 : (monomial b r : CoordPolynomial K fun _ : Fin N => m + 1) = C r * monomial b 1 := by
      rw [C_mul_monomial, mul_one]
  have h2 : ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (monomial b 1) =
      Polynomial.X ^ teichmullerExponent p (Pi.single j 1 : Fin N → ℕ) b *
        ev K _ (CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N => m + 1) →ₐ[K] ScalingPolynomial K m N) :
          (CoordPolynomial K fun _ : Fin N => m + 1) →+* ScalingPolynomial K m N) (wittVariables p (fun _ : Fin N => m + 1)
              K)) (monomial b 1) :=
    eval_teichmuller_scaled_monomial2 _ _ _ _
  have h3 : ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (C r) = algebraMap K (ScalingPolynomial K m N) r :=
    (ev K (fun _ : Fin N => m + 1) _).commutes r
  rw [h1, map_mul, h2, h3, ← ev_map_eq, ev_witt_variables, Polynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq,
    Polynomial.CAlgHom_apply, Polynomial.C_mul]
  ring

theorem coeff_singleSlotScaled_eval {m N : ℕ} (j : Fin N) (R : CoordPolynomial K fun _ : Fin N => m + 1)
    (a : WittMultiIndex fun _ : Fin N => m + 1) :
    (Polynomial.coeff (ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) R)
      (teichmullerExponent p (Pi.single j 1 : Fin N → ℕ) a)).coeff a = R.coeff a := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [eval_singleSlotScaled_monomial, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b _ hba
    split_ifs <;> simp [coeff_monomial, hba]
  · intro ha
    simp [notMem_support_iff.1 ha]

end

theorem matrix_derivative_slot_weight_bound : DerivativePreservesLowerWeight := by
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
  set ι₂ : ScalingPolynomial K m N →ₐ[K] ScalingCoordinatePolynomial K m N := IsScalarTower.toAlgHom K _ _ with hι₂
  have hIotaEqC : ∀ b, ι₂ b = C b := fun b => rfl
  set baseVar : ScalingCoordinatePolynomial K m N := C Polynomial.X with hTMem
  set τ : WittVector p (ScalingCoordinatePolynomial K m N) := WittVector.teichmuller p baseVar with hτ
  set mappedFamily : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) :=
    CoordinateFamily.map (ι₂ : ScalingPolynomial K m N →+* ScalingCoordinatePolynomial K m N)
        (singleSlotScaledVariables (p := p) (K := K) m N
        j) with hxE
  set wittMatrix : Matrix (Fin N) (Fin N) (WittVector p (ScalingCoordinatePolynomial K m N)) :=
    squareSite.map (WittVector.map (algebraMap K (ScalingCoordinatePolynomial K m N))) with hCBound2
  set ε : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) := wittVariables p (fun _ : Fin N =>
      m + 1) (ScalingPolynomial K m N) with hε
  set ε' : Fin N → WittVector p (ScalingCoordinatePolynomial K m N) := Matrix.mulVec wittMatrix⁻¹ ε with hε'
  set η : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) := fun l => τ * ε l with hη
  set evalFamily : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) :=
    CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) mappedFamily : (CoordPolynomial K fun _ : Fin N =>
        m + 1) →+* ScalingCoordinatePolynomial K m N)
      (matrixActionFamily p K m N squareSite) with hNormLe6
  set V : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) := fun l =>
    WittVector.map (ι₂ : ScalingPolynomial K m N →+* ScalingCoordinatePolynomial K m N)
        (CoordinateFamily.map ((Polynomial.CAlgHom : (CoordPolynomial K fun _ : Fin N => m + 1) →ₐ[K] ScalingPolynomial K m N) :
          (CoordPolynomial K fun _ : Fin N => m + 1) →+* ScalingPolynomial K m N) (wittVariables p (fun _ : Fin N => m + 1) K) l) +
      (if l = j then 1 else τ) * ε' l with hV
  set W : CoordinateFamily p (Fin N) (ScalingCoordinatePolynomial K m N) := fun l => τ ^ (Pi.single j 1 : Fin N →
      ℕ) l * V l with hW
  have hWx : ∀ l, W l = mappedFamily l + τ * ε' l := by
    intro l
    simp only [hW, hV, hxE, CoordinateFamily.map, singleSlotScaledVariables, map_mul, map_pow, WittVector.map_teichmuller,
      RingHom.coe_coe, hIotaEqC, Pi.single_apply]
    split_ifs <;> ring
  have hunit : IsUnit wittMatrix.det := by
    have h : wittMatrix.det = WittVector.map (algebraMap K (ScalingCoordinatePolynomial K m
        N)) squareSite.det := (RingHom.map_det _ squareSite).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hAux).map _
  have hinv : ∀ i, ∑ j', wittMatrix i j' * ε' j' = ε i := by
    intro i
    have h : Matrix.mulVec wittMatrix ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hTruncateEq : ∀ i, WittVector.truncate (m + 1)
      (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) W : (CoordPolynomial K fun _ : Fin N =>
          m + 1) →+* ScalingCoordinatePolynomial K m N)
        (matrixActionFamily p K m N squareSite) i) = WittVector.truncate (m + 1) ((evalFamily + η) i) := by
    intro i
    rw [Pi.add_apply, map_add, hNormLe6, truncate_eval_matrix_family, truncate_eval_matrix_family, ← map_add]
    congr 1
    simp only [hWx, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hη]
    beta_reduce
    rw [← hinv i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [hCBound2, Matrix.map_apply]
    ring
  have hG : ev K _ W (ev K _ (matrixActionFamily p K m N squareSite) P) = ev K (fun _ : Fin N => m + 1) (evalFamily +
      η) P := by
    rw [ev_map_eq]
    exact DFunLike.congr_fun (ev_eq_of_truncate_eq hTruncateEq) P
  have hEvalMemSpan : ev K _ W (ev K _ (matrixActionFamily p K m N squareSite) P) ∈ Ideal.span {baseVar ^ k} := by
    set Q := ev K (fun _ : Fin N => m + 1) (matrixActionFamily p K m N squareSite) P with hQ
    rw [Q.as_sum, map_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hka : k ≤ teichmullerExponent p (Pi.single j 1 : Fin N → ℕ) a := by
      have h1 : δ ≤ indexWeight p (indicatorWeight2 {j}) a := by
        have h := hP j
        rw [weightAtLeast, mem_restrictSupport_iff] at h
        exact h (Finset.mem_coe.2 ha)
      have h2 := teichmullerExponent_eq_scaled_weight (p := p) (Pi.single j 1 : Fin N → ℕ) a
      rw [hsj] at h2
      exact Nat.ceil_le.2 (by rw [h2]; exact mul_le_mul_of_nonneg_right h1 hp.le)
    have hEvalMonomial : ev K _ W (monomial a 1) = baseVar ^ teichmullerExponent p (Pi.single j 1 : Fin N →
        ℕ) a * ev K _ V (monomial a 1) :=
      eval_teichmuller_scaled_monomial2 baseVar _ V a
    rw [show (monomial a (Q.coeff a) : CoordPolynomial K fun _ : Fin N => m + 1) = C (Q.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one], map_mul, hEvalMonomial, ← Nat.add_sub_cancel' hka, pow_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton_self _)))
  have hDerivativeTermEq : ∀ J, ev K (fun _ : Fin N => m + 1) evalFamily (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (ev K _ (matrixActionFamily p K m N squareSite) (D p
          K J P)) *
        Polynomial.X ^ teichmullerExponent p (fun _ : Fin N => 1) J) := by
    intro J
    have hEtaMonomial : ev K _ η (monomial J 1) = baseVar ^ teichmullerExponent p (fun _ : Fin N =>
        1) J * ev K _ ε (monomial J 1) := by
      have h := eval_teichmuller_scaled_monomial2 (p := p) (K := K) baseVar (fun _ : Fin N => 1) ε J
      simpa only [pow_one] using h
    rw [hNormLe6, ← ev_map_eq, hxE, ← ev_map_eq, hEtaMonomial, hε, eval_wittVariables_monomial_one, hIotaEqC,
        hTMem, ← C_pow, ← mul_assoc, ←
        C_mul,
      C_mul_monomial, mul_one]
  have hEvalAddCoeff : (ev K (fun _ : Fin N => m + 1) (evalFamily + η) P).coeff I =
      ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (ev K _ (matrixActionFamily p K m N squareSite) (D p K I P)) *
        Polynomial.X ^ teichmullerExponent p (fun _ : Fin N => 1) I := by
    rw [ev_add_taylor evalFamily η P (Finset.subset_insert I _), coeff_sum]
    simp only [hDerivativeTermEq, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  obtain ⟨G, hFactorEq⟩ := Ideal.mem_span_singleton.1 (hG ▸ hEvalMemSpan)
  have hDerivativeEval : ev K _ (singleSlotScaledVariables (p := p) (K := K) m N j) (ev K _ (matrixActionFamily p K m N squareSite) (D p K
      I P)) *
      Polynomial.X ^ teichmullerExponent p (fun _ : Fin N => 1) I = Polynomial.X ^ k * G.coeff I := by
    rw [← hEvalAddCoeff, hFactorEq, hTMem, ← C_pow, coeff_C_mul]
  rw [weightAtLeast, mem_restrictSupport_iff]
  intro a ha
  have ha' : (ev K _ (matrixActionFamily p K m N squareSite) (D p K I P)).coeff a ≠ 0 := mem_support_iff.1
      (Finset.mem_coe.1 ha)
  have hKLeWeightSum : k ≤ teichmullerExponent p (Pi.single j 1 : Fin N → ℕ) a + teichmullerExponent p (fun _ : Fin N =>
      1) I := by
    by_contra hlt
    have h := congrArg (fun f => Polynomial.coeff f
      (teichmullerExponent p (Pi.single j 1 : Fin N → ℕ) a + teichmullerExponent p (fun _ : Fin N => 1) I)) hDerivativeEval
    simp only at h
    rw [Polynomial.coeff_mul_X_pow, mul_comm (Polynomial.X ^ k), Polynomial.coeff_mul_X_pow',
      if_neg hlt] at h
    apply ha'
    rw [← coeff_singleSlotScaled_eval (p := p) j, h]
    simp
  have h3 := teichmullerExponent_eq_scaled_weight (p := p) (Pi.single j 1 : Fin N → ℕ) a
  have h4 := teichmullerExponent_eq_scaled_weight (p := p) (fun _ : Fin N => 1) I
  rw [hsj] at h3
  rw [h1f] at h4
  have h5 : δ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have hKLeScaledWeight : (k : ℝ) ≤ (indexWeight p (indicatorWeight2 {j}) a + indexWeight p 1 I) * (p : ℝ) ^ m := by
    have h := (Nat.cast_le (α := ℝ)).2 hKLeWeightSum
    rw [Nat.cast_add, h3, h4] at h
    linarith
  have h7 : δ ≤ indexWeight p (indicatorWeight2 {j}) a + indexWeight p 1 I := le_of_mul_le_mul_right (h5.trans hKLeScaledWeight) hp
  change δ - c ≤ indexWeight p (indicatorWeight2 {j}) a
  linarith

end ArithBounds.SubspaceTheorem2
