/- Reading edition
Records weight and vanishing facts for Frobenius lifts of the second coordinate and for
coefficient products, and combines imported hypotheses into the root approximation
certificate.
-/

module
public import P.Roth.D.DepthTwoFactorAuxiliaryComponents
public import P.Roth.C.CertificateWeightUnderWittSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem data_of_squarefree_form {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : SquarefreeHomogeneousForm d F) (hd : 3 ≤ d) :
    Data2 1 1 d F where
  pos := one_pos
  le := le_rfl
  wittAdditionPullback := Nat.coprime_one_left 1
  hundred_le_lam := by omega
  iso := by
    have h : wt 1 1 = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact hF.1
  hSquarefree2 := hF.2
  paired_common_condition_proof := Or.inl ⟨rfl, rfl⟩

theorem realWeights_one_one : realWeights 1 1 = 1 := by
  funext i
  fin_cases i <;> simp [realWeights]

theorem certificate_mem_exactWeight (p : ℕ) [Fact p.Prime] (a b E : ℕ) (Q : MonicPolynomialData.AuxiliaryPolynomial2 p)
    (hQ : MonicPolynomialData.IsWeightedHomogeneousInAuxiliary p a b E Q) :
    MonicPolynomialData.copyIndex p a b Q ∈ exactWeight p binaryDepthTwo (PrimeCoordinates.PrimeFieldClosure p)
        (realWeights a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (MonicPolynomialData.copyIndex p a b Q).IsWeightedHomogeneous (fun v : CoordIndex binaryDepthTwo =>
      realWeights a b v.1.1 * coordWeight p v)
      ((E : ℝ) / p) := by
    rw [MonicPolynomialData.copyIndex, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine MonicPolynomialData.real_weighted_homogeneous_sum _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (MonicPolynomialData.lo_weighted_homogeneous a b _ (hQ j).1).mul
          ((MonicPolynomialData.shifted_weighted_homogeneous p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro m hm
      exact absurd (by simp) hm
  exact mem_exactWeight_iff.2 fun m hm => hh (mem_support_iff.1 hm)

theorem frobeniusLift_X_one (p : ℕ) [Fact p.Prime] :
    wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) =
        X (MonicPolynomialData.depthTwoCoordIdx 1 0) ^ p := by
  rw [wittFrobeniusSubstitution, aeval_X]
  simp only [wittVariables, WittVector.coeff_mk]
  rw [dif_pos (by norm_num), show binaryDepth 2 1 - 1 = 1 from rfl, pow_one]
  rfl

theorem frobeniusLift_pow_mem_exactWeight (p : ℕ) [Fact p.Prime] (K : ℕ) :
    wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K ∈
        exactWeight p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (K : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := ((isWeightedHomogeneous_X (PrimeCoordinates.PrimeFieldClosure p)
    (fun v : CoordIndex (binaryDepth 2) => (1 : Fin 2 → ℝ) v.1.1 * coordWeight p v)
        (MonicPolynomialData.depthTwoCoordIdx 1 0)).pow p).pow K
  have e : K • (p • ((1 : Fin 2 → ℝ) (MonicPolynomialData.depthTwoCoordIdx 1 0).1.1 * coordWeight p
      (MonicPolynomialData.depthTwoCoordIdx 1 0))) = (K : ℝ) := by
    have hd : coordWeight p (MonicPolynomialData.depthTwoCoordIdx 1 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
    rw [hd, nsmul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul, zero_add, pow_one]
    field_simp <;> ring
  rw [e] at h
  rw [frobeniusLift_X_one]
  exact mem_exactWeight_iff.2 fun m hm => h (mem_support_iff.1 hm)

theorem coeff_pow_mul_mem_vanishing_ideal (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (f : WittVector p (CoordPolynomial K dep)) {ν j : ℕ} (hj : j ≤ ν) :
    f.coeff 0 ^ (p * (ν - j)) * f.coeff 1 ^ j ∈ weightIdeal2 p K dep 2 f ν := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set v₀ : CoordIndex (fun _ : Unit => 2) := ⟨((), 0), by norm_num⟩ with hv₀
  set v₁ : CoordIndex (fun _ : Unit => 2) := ⟨((), 1), by norm_num⟩ with hv₁
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨X v₀ ^ (p * (ν - j)) * X v₁ ^ j, ?_, ?_⟩)
  · have h := ((isWeightedHomogeneous_X K
      (fun v : CoordIndex (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * coordWeight p v) v₀).pow (p * (ν - j))).mul
      ((isWeightedHomogeneous_X K
      (fun v : CoordIndex (fun _ : Unit => 2) => (1 : Unit → ℝ) v.1.1 * coordWeight p v) v₁).pow j)
    have e : (p * (ν - j)) • ((1 : Unit → ℝ) v₀.1.1 * coordWeight p v₀) + j • ((1 : Unit → ℝ) v₁.1.1 * coordWeight p v₁) =
        (ν : ℝ) := by
      have h0 : coordWeight p v₀ = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
      have h1 : coordWeight p v₁ = (p : ℝ) ^ (1 + 1) / (p : ℝ) ^ 2 := rfl
      rw [h0, h1, nsmul_eq_mul, nsmul_eq_mul]
      simp only [Pi.one_apply, one_mul]
      rw [Nat.cast_mul, Nat.cast_sub hj]
      field_simp <;> ring
    rw [e] at h
    exact mem_weightedDegGeOne.2 fun m hm => (h (mem_support_iff.1 hm)).ge
  · rw [AlgHom.toLinearMap_apply, map_mul, map_pow, map_pow, ev_X, ev_X]

theorem root_approx_certificate_of_components (h2 : MonicPolynomialData.NonvanishingAuxiliaryExistence) (hS :
    MonicPolynomialData.DivisibleExpansionChangeDirection) (hD : MonicPolynomialData.CoprimeDirectionalPairExistence)
    (hE : MonicPolynomialData.CertificateWeightBound) (h3 : MonicPolynomialData.BoundedWittCertificateExpansion)
    (hDataZ : MonicPolynomialData.CertificateEvaluationOnConstants) : RootApproxCertificate := by
  intro p _ d ν F x y hF hd hν hp hGood hxy
  have hΦ : Data2 1 1 d F := data_of_squarefree_form hF hd
  have hFifth : d + 2 < p := by
    have h1 : d + ν + 2 ≤ (d + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hx : ¬ (p : ℤ) ∣ (![x, y] : Fin 2 → ℤ) 0 * (![x, y] : Fin 2 → ℤ) 1 * eval ![x, y] F := hxy
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, -, -, hr₁, hd₁, -, -, -, -, -⟩ := hD p 1 1 d F hΦ hGood hFifth
  obtain ⟨Q, E, T, hT, hBoundAux4, hiso, hEstimateAux, hind, hNonzero⟩ := h2 p 1 1 d ν l₁ m₁ F ![x, y] hΦ hGood hν hp hr₁ hd₁ hx
  obtain ⟨K', A, hK', -, hsum⟩ := h3 p 1 1 d ν E T F Q hΦ hGood hν hp hT hBoundAux4 hiso
    (fun l m hr hdm => hS p 1 1 d (p * ν) F l₁ m₁ l m Q hΦ hGood hFifth hr₁ hd₁ hr hdm hind) 1
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨(((d + ν + 2) ^ 3 : ℕ) : ℝ) + (E : ℝ) / p, MonicPolynomialData.copyIndex p 1 1 Q, ?_, ?_, ?_, ?_, ?_⟩
  · have hEPrime : (E : ℝ) / p ≤ Real.sqrt (2 * d) * (ν + 1 / 2) + 1 := by
      rw [div_le_iff₀ hpos]
      simp only [Nat.cast_one] at hEstimateAux
      rw [show (d : ℝ) * (1 + 1) = 2 * d by ring] at hEstimateAux
      linarith [mul_comm (p : ℝ) (Real.sqrt (2 * d) * (ν + 1 / 2) + 1)]
    push_cast
    linarith
  · rw [add_sub_cancel_left]
    have h := hE p 1 1 E Q hiso
    rwa [realWeights_one_one] at h
  · have hq := certificate_mem_exactWeight p 1 1 E Q hiso
    rw [realWeights_one_one] at hq
    exact weightedHomog_mul_mem (frobeniusLift_pow_mem_exactWeight p ((d + ν + 2) ^ 3)) hq
  · rw [← Nat.sub_add_cancel hK', pow_add, mul_assoc]
    have hs : wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ K' *
        MonicPolynomialData.copyIndex p 1 1 Q =
        ∑ j ∈ Finset.range (ν + 1), (binaryFormWittEval p 2 F).coeff 0 ^ (p * (ν - j)) * (binaryFormWittEval p 2 F).coeff 1 ^ j * A j :=
      hsum
    rw [hs]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
    exact coeff_pow_mul_mem_vanishing_ideal p (binaryFormWittEval p 2 F) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  · have hFrob : wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) =
      MonicPolynomialData.copyIndex p 1 1 (Polynomial.C (X 1 ^ p)) := by
      rw [frobeniusLift_X_one, MonicPolynomialData.copyIndex, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      show X (MonicPolynomialData.depthTwoCoordIdx 1 0) ^ p = MonicPolynomialData.lo p (X 1 ^ p)
      rw [map_pow, MonicPolynomialData.lo, rename_X]
    have hy : ¬ (p : ℤ) ∣ y := fun h => hxy (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) _)
    rw [hFrob, map_mul, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) hNonzero
    show MonicPolynomialData.evalAuxiliaryAtIntegerWittPoint p 1 1 ![x, y] (Polynomial.C (X 1 ^ p)) ≠ 0
    rw [hDataZ]
    simp only [eval_pow, eval_X, Matrix.cons_val_one, Matrix.head_cons]
    exact pow_ne_zero _ fun h => hy ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p y).1 h)

end ArithmeticCore.Roth2
