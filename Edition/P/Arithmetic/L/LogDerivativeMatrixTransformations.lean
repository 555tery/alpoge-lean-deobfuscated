/- Reading edition
Defines logarithmic derivative matrices and derives change of basis formulas expressing
their determinants through logarithmic Jacobians and ratios of such Jacobians.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.L.LogJacobianChangeOfCoordinates
public import P.Arithmetic.U.UnitLogarithmicDerivativeIntegrality
public import P.Arithmetic.V.ValuationAdaptedLogJacobianTuples

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

def logDerivMatrix {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem derivation_eq_sum_shift_deriv (ext : LogJacobianBounds.DerivationBasisExtensionality) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
        {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shiftDerivation c w) := by
  classical
  have hTB := (LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat _).2 (transcendence_basis_of_pair_bounded hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.shiftDerivation c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.shiftDerivation c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shiftDerivation c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.shiftDerivation c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) hTB d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v hWitness
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hWitness
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem exists_dual_log_deriv_expansion (dual : LogJacobianBounds.DualDerivationsExist2) (ext :
    LogJacobianBounds.DerivationBasisExtensionality)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨DomainSizeBound, -, hDStep⟩ := dual M ⊥ ι ξ ((LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat ξ).2 hξ)
  have hXiNeZero : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • DomainSizeBound j
  have hFEval2 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * DomainSizeBound j (ξ k) = _
    rw [hDStep]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, hFEval2, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply, sub_eq_zero]
      simp_rw [hFEval2]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (hXiNeZero k)]
  conv_lhs => rw [hsum]
  rw [LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply]

theorem det_log_deriv_matrix_factorization (ext : LogJacobianBounds.DerivationBasisExtensionality) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
        {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (logDerivMatrix F w).det = algebraMap P.K L (P.logJacobian2 w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (logDerivMatrix F (P.x ∘ T)).det := by
  have h : logDerivMatrix F w = (algebraMap P.K L).mapMatrix (EffectiveDerivationBounds.HasBoundedGaussianWitness.logDerivMatrix3 P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * logDerivMatrix F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, logDerivMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      EffectiveDerivationBounds.HasBoundedGaussianWitness.logDerivMatrix3, Function.comp_apply]
    rw [derivation_eq_sum_shift_deriv ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem det_dual_log_deriv_eq_jacobian_ratio {P : Pair} (u : Fin P.n → P.K) (hu : P.logJacobian2 u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L
        (EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u l a))
    (w : Fin P.n → P.K) :
    (logDerivMatrix D w).det = algebraMap P.K L (P.logJacobian2 w / P.logJacobian2 u) := by
  have h : logDerivMatrix D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => EffectiveDerivationBounds.HasBoundedGaussianWitness.dualLogDerivation P u i (w l) / w l) := by
    ext l i
    simp [logDerivMatrix, hD, map_div₀]
  rw [h, ← RingHom.map_det, EffectiveDerivationBounds.HasBoundedGaussianWitness.log_jacobian_eq_det_mul P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem log_deriv_matrix_change_of_basis {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    logDerivMatrix D w = logDerivMatrix F w * logDerivMatrix D ξ := by
  ext a l
  simp only [logDerivMatrix, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
