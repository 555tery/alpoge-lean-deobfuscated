/- Reading edition
Constructs an admissible derivation basis for a bounded pair and preserves form bounds and
Gaussian rank by rescaling with the Jacobian change factor.
-/

module
public import P.Arithmetic.P.PairHeightTransferPreliminaries
public import P.Vojta.A.AssembledLogJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open StatementData MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

section Helpers
variable {K : Type} [Field K] [CharZero K]

private theorem is_algebraic_adjoin_of_alg_of_size12 {ι : Type} {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : AlgOfSize2 g y a) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hHNeZero, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hMapZero : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hHNeZero (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hMapZero))

private theorem is_transcendence_basis_of_pair_bounded2 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hP : PairBounded2 g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (is_algebraic_adjoin_of_alg_of_size12 hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E :=
    (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.auxProof ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

private theorem sum_smul_derivation_apply {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

private theorem exists_dual_derivation_basis4 (hD : DualDerivationsExist) (hE : LogJacobianBounds.DerivationBasisExtensionality) {n : ℕ}
    {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧
        ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hDSpec⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sum_smul_derivation_apply]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [hDSpec]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sum_smul_derivation_apply, hDSpec] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have hSpanTop : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli hSpanTop, fun i j => by rw [Basis.mk_apply]; exact hDSpec i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

private theorem derivation_matrix_det_ne_zero_of_dual {n : ℕ} {t : Fin n → K} (shiftDerivation b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) :
    (Matrix.of fun l j => shiftDerivation j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => shiftDerivation.repr (b l) j) *
      Matrix.transpose (Matrix.of fun l j => shiftDerivation j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sum_smul_derivation_apply, shiftDerivation.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

private theorem log_jacobian_change_of_basis {n : ℕ} {t : Fin n → K} (shiftDerivation b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => shiftDerivation j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => shiftDerivation j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (shiftDerivation j)) (u i), sum_smul_derivation_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end Helpers

abbrev withDerivationBasis (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) : Pair :=
  { P with shiftDerivation := b }

theorem exists_admissible_basis_change {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : PairBounded2 g P T) :
    ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K),
      δ ≠ 0 ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (withDerivationBasis P b) T ∧
        ∀ u : Fin P.n → P.K, P.logJacobian2 u = (withDerivationBasis P b).logJacobian2 u * δ := by
  obtain ⟨b, hbt, hb⟩ :=
    exists_dual_derivation_basis4 LogJacobianBounds.finite_dual_derivations_exist LogJacobianBounds.derivation_eq_zero_of_basis (is_transcendence_basis_of_pair_bounded2 P T hP)
  refine ⟨b, (Matrix.of fun l j => P.shiftDerivation j ((P.x ∘ T) l)).det, derivation_matrix_det_ne_zero_of_dual P.shiftDerivation b hbt,
    fun i j => ?_, fun u => log_jacobian_change_of_basis P.shiftDerivation b hb u⟩
  change b j (P.x (T i)) = _
  rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
  exact if_congr eq_comm rfl rfl

theorem form_family_bounded_of_basis_change {g m k N : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {f : Fin N → P.K} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (hJac : ∀ u : Fin P.n → P.K, P.logJacobian2 u = (withDerivationBasis P b).logJacobian2 u * δ)
    (h : FormsBounded2 g P T m k f) : FormsBounded2 g (withDerivationBasis P b) T m k fun i => f i / δ ^ m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i => ?_⟩
  change QuotOfSize2 g P.x (f i / δ ^ m / (withDerivationBasis P b).logJacobian2 (P.x ∘ T) ^ m)
  have e : f i / δ ^ m / (withDerivationBasis P b).logJacobian2 (P.x ∘ T) ^ m =
      f i / P.logJacobian2 (P.x ∘ T) ^ m := by
    rw [hJac (P.x ∘ T)]
    ring
  rw [e]
  exact h3 i

theorem gaussian_rank_of_basis_change {g m k N : ℕ} {P : Pair} {f : Fin N → P.K}
    {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)} {δ : P.K}
    (hJac : ∀ u : Fin P.n → P.K, P.logJacobian2 u = (withDerivationBasis P b).logJacobian2 u * δ)
    (h : HasBoundedGaussianWitness g P m k f) : HasBoundedGaussianWitness g (withDerivationBasis P b) m k fun i => f i / δ ^ m := by
  obtain ⟨t, ht, u, hu, hF⟩ := h
  refine ⟨t, ht, u, hu, fun O c hq hc => ?_⟩
  obtain ⟨I, hI, hmem, hunit⟩ := hF O c hq hc
  have hIndexJ := hJac (u ∘ I)
  refine ⟨I, fun h0 => hI (by rw [hIndexJ]; exact mul_eq_zero_of_left h0 δ), fun i => ?_, hunit⟩
  change f i / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 (u ∘ I) ^ m) ∈ O
  have e : f i / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 (u ∘ I) ^ m) =
      f i / (P.x c ^ k * P.logJacobian2 (u ∘ I) ^ m) := by
    rw [hIndexJ]
    ring
  rw [e]
  exact hmem i

end ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
