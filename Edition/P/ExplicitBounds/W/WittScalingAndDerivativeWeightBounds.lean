/- Reading edition
Relates Teichmüller scaling to total Witt weight and verifies truncated substitution
identities for matrix multiplication and variable powers to control derivative weight
loss.
-/

import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingSpecs
import P.ExplicitBounds.W.WittTeichmullerPowerCongruence
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

abbrev ExtendedWittPolynomial (K : Type) [Field K] (m N : ℕ) : Type := CoordPolynomial K fun _ : Fin (N + 1) => m + 1

abbrev NestedWittPolynomial (K : Type) [Field K] (m N : ℕ) : Type := CoordPolynomial (ExtendedWittPolynomial K m N) fun _ : Fin N => m + 1

def initialWittCoordinate (m N : ℕ) : CoordIndex fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

def totalWittExponent (p : ℕ) {ι : Type} {dep : ι → ℕ} (J : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) J

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem totalWittExponent_eq_scaled_weight {ι : Type} {m : ℕ} (a : WittMultiIndex fun _ : ι => m + 1) :
    (totalWittExponent p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [totalWittExponent, indexWeight]
  | add a b ha hb =>
    have h1 : totalWittExponent p (a + b) = totalWittExponent p a + totalWittExponent p b := map_add _ _ _
    have h2 : indexWeight p 1 (a + b) = indexWeight p 1 a + indexWeight p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [totalWittExponent, indexWeight, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, coordWeight]
    push_cast
    field_simp
    ring

theorem eval_uniform_teichmuller_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra
    K B]
    (c : B) (J : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p (C c : CoordPolynomial B dep) * wittVariables p dep B l) (monomial J 1) =
      C (c ^ totalWittExponent p J) * monomial J 1 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [totalWittExponent]
  | add a b ha hb =>
    have hK : (monomial (a + b) 1 : CoordPolynomial K dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have h : (monomial (a + b) 1 : CoordPolynomial B dep) = monomial a 1 * monomial b 1 := by
        rw [monomial_mul, one_mul]
    have hw : totalWittExponent p (a + b) = totalWittExponent p a + totalWittExponent p b := map_add _ _ _
    rw [hK, h, map_mul, ha, hb, hw, pow_add, map_mul]
    ring
  | single v k =>
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial]
    simp only [map_pow, ev_X]
    rw [WittAuxiliary.teichmuller_mul_coeff2, AdditionPullback.witt_variable_coeff_of_lt]
    simp only [totalWittExponent, Finsupp.weight_single, smul_eq_mul, map_pow]
    ring

theorem truncate_eval_matrix_family {N m : ℕ} {S : Type} [CommRing S] [Algebra K S]
    (matrix2 : Matrix (Fin N) (Fin N) (WittVector p K)) (x : CoordinateFamily p (Fin N) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) x : (CoordPolynomial K fun _ : Fin N => m + 1) →+* S)
          (matrixActionFamily p K m N matrix2) i) =
      WittVector.truncate (m + 1) (∑ j, WittVector.map (algebraMap K S) (matrix2 i j) * x j) := by
  have hC : ∀ c : WittVector p K,
      WittVector.map (ev K (fun _ : Fin N => m + 1) x : (CoordPolynomial K fun _ : Fin N => m + 1) →+* S)
        (WittVector.map (C : K →+* CoordPolynomial K fun _ : Fin N => m + 1) c) = WittVector.map (algebraMap K
            S) c := by
    intro c
    ext n
    simp only [WittVector.map_coeff, RingHom.coe_coe]
    exact (ev K (fun _ : Fin N => m + 1) x).commutes _
  simp only [CoordinateFamily.map, matrixActionFamily, map_sum, map_mul, hC]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin N => m + 1) x j

theorem truncate_eval_power_family {N m : ℕ} {S : Type} [CommRing S] [Algebra K S] (e : Fin N → ℕ)
    (W : CoordinateFamily p (Fin (N + 1)) S) (i : Fin N) :
    WittVector.truncate (m + 1)
        (CoordinateFamily.map (ev K (fun _ : Fin (N + 1) => m + 1) W : (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) →+* S)
          (twistFamily p K m N e) i) =
      WittVector.truncate (m + 1) (W 0 ^ e i * W i.succ) := by
  simp only [CoordinateFamily.map, twistFamily, map_mul, map_pow]
  congr 1
  · exact congrArg (· ^ e i) (truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W 0)
  · exact truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin (N + 1) => m + 1) W i.succ

end

theorem power_substitution_derivative_bound : DerivativePreservesVanishing := by
  intro p _ K _ _ N r₁ m c matrix2 e P σ hSigma he hQ I hI
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  set R := (m + 1) * r₁ with hR
  set k := ⌈σ * (p : ℝ) ^ m⌉₊
  set t : ExtendedWittPolynomial K m N := X (initialWittCoordinate m N) with ht
  set Q : ExtendedWittPolynomial K m N := ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N matrix2) P) with hQDef
  have hQa : Q ∈ Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (initialWittCoordinate m N) k}) := by
    rw [mem_ideal_span_monomial_image]
    rw [vanishingOrderSubmodule, mem_restrictSupport_iff] at hQ
    intro a ha
    refine ⟨_, rfl, Finsupp.single_le_iff.2 (Nat.ceil_le.2 ?_)⟩
    have h := hQ (Finset.mem_coe.2 ha)
    exact (le_div_iff₀ hp).1 h
  set ι₀ : ExtendedWittPolynomial K m N →ₐ[K] NestedWittPolynomial K m N := IsScalarTower.toAlgHom K _ _
  have hIotaEqC : ∀ b, ι₀ b = C b := fun b => rfl
  set wittParam : WittVector p (NestedWittPolynomial K m N) :=
    WittVector.map (ι₀ : ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N) (wittVariables p (fun _ : Fin (N + 1) => m + 1) K
        0) with huMem
  set wittVars : Fin N → WittVector p (NestedWittPolynomial K m N) := fun j =>
    WittVector.map (ι₀ : ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N) (wittVariables p (fun _ : Fin (N + 1) => m + 1) K
        j.succ)
  set τ : WittVector p (NestedWittPolynomial K m N) := WittVector.teichmuller p (ι₀ t) with hτ
  set wittMatrix : Matrix (Fin N) (Fin N) (WittVector p (NestedWittPolynomial K m N)) :=
    matrix2.map (WittVector.map (algebraMap K (NestedWittPolynomial K m N)))
  set ε : CoordinateFamily p (Fin N) (NestedWittPolynomial K m N) := wittVariables p (fun _ : Fin N =>
      m + 1) (ExtendedWittPolynomial K m N)
  set ε' : Fin N → WittVector p (NestedWittPolynomial K m N) := Matrix.mulVec wittMatrix⁻¹ ε with hε'
  set Y : Fin N → WittVector p (NestedWittPolynomial K m N) := fun j =>
    wittVars j + τ ^ ((m + 1) * (r₁ - e j)) * approxInverse p (m + 1) wittParam ^ e j * ε' j with hY
  set W : CoordinateFamily p (Fin (N + 1)) (NestedWittPolynomial K m N) := Fin.cons wittParam Y
  set η : CoordinateFamily p (Fin N) (NestedWittPolynomial K m N) := fun l =>
    WittVector.teichmuller p (C (t ^ R) : NestedWittPolynomial K m N) * wittVariables p (fun _ : Fin N => m + 1) (ExtendedWittPolynomial K
        m N) l with hη
  set evalFamily : CoordinateFamily p (Fin N) (NestedWittPolynomial K m N) :=
    CoordinateFamily.map (ev K (fun _ : Fin N => m + 1) (CoordinateFamily.map (ι₀ :
        ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N) (twistFamily p K
        m N e)) :
      (CoordPolynomial K fun _ : Fin N => m + 1) →+* NestedWittPolynomial K m N) (matrixActionFamily p K m N matrix2) with hNormLe6
  have hParamCoeffZero : wittParam.coeff 0 = ι₀ t := by
    rw [huMem, WittVector.map_coeff, ht]
    exact congrArg _ (AdditionPullback.witt_variable_coeff_of_lt (p := p) (K := K) (initialWittCoordinate m N))
  have hTruncateMul : WittVector.truncate (m + 1) wittParam * WittVector.truncate (m + 1) (approxInverse p (m + 1)
      wittParam) =
      WittVector.truncate (m + 1) τ ^ (m + 1) := by
    rw [← map_mul, ← map_pow, AdditionPullback.truncate_eq_iff_coeff]
    intro j hj
    rw [mul_factor_coeff_eq_teichmuller_pow p _ (m + 1) wittParam j hj, hParamCoeffZero, hτ]
  have hunit : IsUnit wittMatrix.det := by
    have h : wittMatrix.det = WittVector.map (algebraMap K (NestedWittPolynomial K m N)) matrix2.det := (RingHom.map_det _
        matrix2).symm
    rw [h]
    exact (WittVector.isUnit_of_coeff_zero_ne_zero _ hSigma).map _
  have hinv : ∀ i, ∑ j, wittMatrix i j * ε' j = ε i := by
    intro i
    have h : Matrix.mulVec wittMatrix ε' = ε := by
      rw [hε', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    exact congrFun h i
  have hTruncatePowMul : ∀ j, WittVector.truncate (m + 1) (wittParam ^ e j * Y j) =
      WittVector.truncate (m + 1) (wittParam ^ e j * wittVars j) +
        WittVector.truncate (m + 1) (τ ^ R) * WittVector.truncate (m + 1) (ε' j) := by
    intro j
    have hRSplit : R = (m + 1) * e j + (m + 1) * (r₁ - e j) := by
      rw [hR, ← mul_add, Nat.add_sub_cancel' (he j)]
    have hTeichPow : WittVector.truncate (m + 1) τ ^ R =
        (WittVector.truncate (m + 1) wittParam * WittVector.truncate (m + 1) (approxInverse p (m + 1)
            wittParam)) ^ e j *
          WittVector.truncate (m + 1) τ ^ ((m + 1) * (r₁ - e j)) := by
      rw [hTruncateMul, ← pow_mul, ← pow_add, ← hRSplit]
    simp only [hY, mul_add, map_add, map_mul, map_pow]
    rw [hTeichPow]
    ring
  have hTeichPow : WittVector.teichmuller p (C (t ^ R) : NestedWittPolynomial K m N) = τ ^ R := by
    have h : (C (t ^ R) : NestedWittPolynomial K m N) = ι₀ t ^ R := by rw [hIotaEqC, map_pow]
    rw [h, map_pow]
  have hTruncateEval : ∀ i, WittVector.truncate (m + 1)
      (CoordinateFamily.map (ev K (fun _ : Fin N => m + 1)
        (CoordinateFamily.map (ev K (fun _ : Fin (N + 1) =>
            m + 1) W : ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N) (twistFamily p
            K m N e)) :
          (CoordPolynomial K fun _ : Fin N => m + 1) →+* NestedWittPolynomial K m N) (matrixActionFamily p K m N matrix2) i) =
      WittVector.truncate (m + 1) ((evalFamily + η) i) := by
    intro i
    have hz : WittVector.truncate (m + 1) (evalFamily i) =
        ∑ j, WittVector.truncate (m + 1) (wittMatrix i j) * WittVector.truncate (m + 1) (wittParam ^ e j * wittVars
            j) := by
      rw [hNormLe6, truncate_eval_matrix_family, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      simp only [CoordinateFamily.map, twistFamily, map_mul, map_pow]
      rfl
    have hEtaEq : η i = τ ^ R * ε i := by rw [hη, hTeichPow]
    calc _ = ∑ j, WittVector.truncate (m + 1) (wittMatrix i j) * WittVector.truncate (m + 1) (wittParam ^ e j * Y
           j) := by
          rw [truncate_eval_matrix_family, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, truncate_eval_power_family]
          rfl
      _ = ∑ j, (WittVector.truncate (m + 1) (wittMatrix i j) * WittVector.truncate (m + 1) (wittParam ^ e j * wittVars
          j) +
            WittVector.truncate (m + 1) (τ ^ R) *
              (WittVector.truncate (m + 1) (wittMatrix i j) * WittVector.truncate (m + 1) (ε' j))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hTruncatePowMul j]
          ring
      _ = WittVector.truncate (m + 1) ((evalFamily + η) i) := by
          rw [Pi.add_apply, map_add, hz, hEtaEq, map_mul, ← hinv i, map_sum, Finset.sum_add_distrib,
              Finset.mul_sum]
          simp only [map_mul]
  have hG : ev K (fun _ : Fin (N + 1) => m + 1) W Q = ev K (fun _ : Fin N => m + 1) (evalFamily + η) P := by
    rw [hQDef, ev_map_eq, ev_map_eq]
    exact DFunLike.congr_fun (ev_eq_of_truncate_eq hTruncateEval) P
  have hgen : ev K (fun _ : Fin (N + 1) => m + 1) W (monomial (Finsupp.single (initialWittCoordinate m N) k) 1) =
      C (monomial (Finsupp.single (initialWittCoordinate m N) k) 1) := by
    rw [← X_pow_eq_monomial, map_pow, map_pow, ev_X]
    congr 1
  have hEvalAddMem : ev K (fun _ : Fin N => m + 1) (evalFamily + η) P ∈
      Ideal.map (C : ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N)
        (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (initialWittCoordinate m N) k})) := by
    have hEvalQMemMap : ev K (fun _ : Fin (N + 1) => m + 1) W Q ∈
        Ideal.map (C : ExtendedWittPolynomial K m N →+* NestedWittPolynomial K m N)
          (Ideal.span ((fun s => monomial s (1 : K)) '' {Finsupp.single (initialWittCoordinate m N) k})) := by
      have hQs : Q ∈ Ideal.span {(monomial (Finsupp.single (initialWittCoordinate m N) k) 1 : ExtendedWittPolynomial K m N)} := by
        rw [← Set.image_singleton (f := fun s => monomial s (1 : K))]
        exact hQa
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton'.1 hQs
      rw [show Q = f * monomial (Finsupp.single (initialWittCoordinate m N) k) 1 from hf.symm, map_mul, hgen]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl, rfl⟩))
    exact hG ▸ hEvalQMemMap
  have hEvalDerivative : ∀ J, ev K (fun _ : Fin N => m + 1) evalFamily (D p K J P) =
      ι₀ (ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N matrix2) (D p K J P))) := by
    intro J
    rw [ev_map_eq ι₀ (twistFamily p K m N e), ev_map_eq]
  have hDerivativeTermEq : ∀ J, ev K (fun _ : Fin N => m + 1) evalFamily (D p K J P) * ev K _ η (monomial J 1) =
      monomial J (ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N matrix2) (D p K J P)) *
        (t ^ R) ^ totalWittExponent p J) := by
    intro J
    rw [hEvalDerivative, hη, eval_uniform_teichmuller_monomial, hIotaEqC, ← mul_assoc, ← map_mul, C_mul_monomial,
        mul_one]
  have hEvalAddCoeff : (ev K (fun _ : Fin N => m + 1) (evalFamily + η) P).coeff I =
      ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N matrix2) (D p K I P)) * (t ^
          R) ^ totalWittExponent p I := by
    rw [ev_add_taylor evalFamily η P (Finset.subset_insert I _), coeff_sum]
    simp only [hDerivativeTermEq, coeff_monomial, Finset.sum_ite_eq', Finset.mem_insert_self, if_true]
  have hCoeffMem := MvPolynomial.mem_map_C_iff.1 hEvalAddMem I
  rw [hEvalAddCoeff, mem_ideal_span_monomial_image] at hCoeffMem
  rw [vanishingOrderSubmodule, mem_restrictSupport_iff]
  intro a ha
  have hmem : a + Finsupp.single (initialWittCoordinate m N) (R * totalWittExponent p I) ∈
      (ev K _ (twistFamily p K m N e) (ev K _ (matrixActionFamily p K m N matrix2) (D p K I P)) *
        (t ^ R) ^ totalWittExponent p I).support := by
    rw [mem_support_iff, ← pow_mul, ht, X_pow_eq_monomial, coeff_mul_monomial, mul_one]
    exact mem_support_iff.1 ha
  obtain ⟨s, hs, hle⟩ := hCoeffMem _ hmem
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hk' : k ≤ a (initialWittCoordinate m N) + R * totalWittExponent p I := by
    simpa using Finsupp.single_le_iff.1 hle
  have h1 : σ * (p : ℝ) ^ m ≤ k := Nat.le_ceil _
  have h2 : (k : ℝ) ≤ a (initialWittCoordinate m N) + ((m : ℝ) + 1) * r₁ * (indexWeight p 1 I * (p : ℝ) ^ m) := by
    have h := (Nat.cast_le (α := ℝ)).2 hk'
    rw [Nat.cast_add, Nat.cast_mul, totalWittExponent_eq_scaled_weight, hR] at h
    push_cast at h
    linarith
  have hScaledWeightLe : ((m : ℝ) + 1) * r₁ * indexWeight p 1 I ≤ (m + 1) * (r₁ + 1) * c := by
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * r₁ := by positivity
    calc ((m : ℝ) + 1) * r₁ * indexWeight p 1 I ≤ ((m : ℝ) + 1) * r₁ * c := mul_le_mul_of_nonneg_left hI h0
      _ ≤ _ := by nlinarith
  change _ ≤ (a (initialWittCoordinate m N) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hScaledWeightLe hp.le]

end ArithBounds.SubspaceTheorem2
