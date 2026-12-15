/- Reading edition
Constructs a Siegel point with algebraically independent real parameters and proves that
its integral symplectic stabilizer consists precisely of the identity and its negative.
-/

module
public import P.AbelianHeights.T.ThetaTransformationHypotheses

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial

variable {g : ℕ}

private def symmetrizedMatrix {S : Type*} [Add S] (v : Fin g × Fin g → S) : Matrix (Fin g) (Fin g) S :=
  Matrix.of fun j k => v (j, k) + v (k, j)

private def fixedPointRealPart {S : Type*} [CommRing S] (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast * X + B.map Int.cast - X * C.map Int.cast * X - X * D.map Int.cast +
    C.map Int.cast

private def fixedPointImagPart {S : Type*} [CommRing S] (A C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast - X * C.map Int.cast - C.map Int.cast * X - D.map Int.cast

private lemma map_matrix_int_cast {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix (Fin g) (Fin g) ℤ) : f.mapMatrix (A.map Int.cast) = A.map Int.cast := by
  ext j k
  simp

private lemma map_fixed_point_real_part {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (fixedPointRealPart A B C D X) = fixedPointRealPart A B C D (f.mapMatrix X) := by
  simp only [fixedPointRealPart, map_add, map_sub, map_mul, map_matrix_int_cast]

private lemma map_fixed_point_imag_part {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (fixedPointImagPart A C D X) = fixedPointImagPart A C D (f.mapMatrix X) := by
  simp only [fixedPointImagPart, map_sub, map_mul, map_matrix_int_cast]

private lemma map_symmetrized_matrix {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : Fin g × Fin g → S) : f.mapMatrix (symmetrizedMatrix v) = symmetrizedMatrix (f ∘ v) := by
  ext j k
  simp [symmetrizedMatrix]

private lemma real_transcendental_over_int : Algebra.Transcendental ℤ ℝ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  rw [Cardinal.mk_real, Cardinal.mk_int, max_self] at hle
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle

private lemma exists_algebraic_independent_real_family (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℤ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℝ
  have : Algebra.Transcendental ℤ ℝ := real_transcendental_over_int
  have hSNonempty : Nonempty s := hs.nonempty_iff_transcendental.2 this
  have hcard := hs.lift_cardinalMk_eq_max_lift
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_int] at hcard
    have hs0 : Cardinal.mk s ≤ Cardinal.aleph0 := (Cardinal.lt_aleph0_of_finite s).le
    have : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hs0) le_rfl
    exact (not_le.mpr Cardinal.aleph0_lt_continuum) this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i)
  have hf : Function.Injective f :=
    (Infinite.natEmbedding s).injective.comp (Fin.val_injective.comp e.injective)
  exact ⟨Subtype.val ∘ f, hs.1.comp f hf⟩

private lemma matrix_eq_zero_of_aeval_eq_zero {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℤ x)
    {P : Matrix (Fin g) (Fin g) (MvPolynomial ι ℤ)}
    (h : (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom.mapMatrix P = 0) : P = 0 := by
  ext j k : 1
  have hjk := congrArg (fun M => M j k) h
  simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.zero_apply] at hjk
  simpa using hx.eq_zero_of_aeval_eq_zero _ hjk

private lemma fixed_point_identities_specialize {x : Fin g × Fin g → ℝ}
    (hx : AlgebraicIndependent ℤ x) (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hBlockZero3 : fixedPointRealPart A B C D (symmetrizedMatrix x) = 0) (hImEq5 : fixedPointImagPart A C D (symmetrizedMatrix x) = 0)
    (v : Fin g × Fin g → ℤ) :
    fixedPointRealPart A B C D (symmetrizedMatrix v) = 0 ∧ fixedPointImagPart A C D (symmetrizedMatrix v) = 0 := by
  let φ := (aeval x : MvPolynomial (Fin g × Fin g) ℤ →ₐ[ℤ] ℝ).toRingHom
  let ψ := (MvPolynomial.eval v : MvPolynomial (Fin g × Fin g) ℤ →+* ℤ)
  have hφ : φ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = x := by
    funext p
    simp [φ]
  have hψ : ψ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = v := by
    funext p
    simp [ψ]
  have h1 : fixedPointRealPart A B C D (symmetrizedMatrix (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    matrix_eq_zero_of_aeval_eq_zero hx (by rw [map_fixed_point_real_part, map_symmetrized_matrix, hφ, hBlockZero3])
  have h2 : fixedPointImagPart A C D (symmetrizedMatrix (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    matrix_eq_zero_of_aeval_eq_zero hx (by rw [map_fixed_point_imag_part, map_symmetrized_matrix, hφ, hImEq5])
  constructor
  · have := congrArg ψ.mapMatrix h1
    rwa [map_fixed_point_real_part, map_symmetrized_matrix, hψ, map_zero] at this
  · have := congrArg ψ.mapMatrix h2
    rwa [map_fixed_point_imag_part, map_symmetrized_matrix, hψ, map_zero] at this

private lemma matrix_map_int_cast_self (A : Matrix (Fin g) (Fin g) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
  ext j k
  simp

private lemma scalar_entries_of_commute_symmetrized (A : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ, A * symmetrizedMatrix v = symmetrizedMatrix v * A) (i j k : Fin g) :
    A j k = if j = k then A i i else 0 := by
  have hoff : ∀ a b : Fin g, a ≠ b → A a b = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (b, b) 1))
    simp [Matrix.mul_apply, symmetrizedMatrix, Pi.single_apply, hab, mul_add, Finset.sum_add_distrib] at this
    omega
  have hdiag : ∀ a b : Fin g, a ≠ b → A a a = A b b := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (a, b) 1))
    simp [Matrix.mul_apply, symmetrizedMatrix, Pi.single_apply, hab, Ne.symm hab] at this
    omega
  split_ifs with hjk
  · subst hjk
    by_cases hij : j = i
    · rw [hij]
    · exact hdiag j i hij
  · exact hoff j k hjk

private lemma block_constraints_of_fixed_identities (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ,
      fixedPointRealPart A B C D (symmetrizedMatrix v) = 0 ∧ fixedPointImagPart A C D (symmetrizedMatrix v) = 0) :
    B = 0 ∧ C = 0 ∧ D = A ∧ ∀ v : Fin g × Fin g → ℤ, A * symmetrizedMatrix v = symmetrizedMatrix v * A := by
  have hZeroMapEqZero : symmetrizedMatrix (0 : Fin g × Fin g → ℤ) = 0 := by
    ext j k
    simp [symmetrizedMatrix]
  obtain ⟨hZeroLeft, hZeroRight⟩ := h 0
  simp only [fixedPointRealPart, fixedPointImagPart, matrix_map_int_cast_self, hZeroMapEqZero, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, sub_zero] at hZeroLeft hZeroRight
  have hD : D = A := (sub_eq_zero.mp hZeroRight).symm
  have htwo : symmetrizedMatrix (fun p : Fin g × Fin g => if p.1 = p.2 then (1 : ℤ) else 0) =
      (2 : ℤ) • (1 : Matrix (Fin g) (Fin g) ℤ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [symmetrizedMatrix]
    · simp [symmetrizedMatrix, hjk, Ne.symm hjk]
  have hC : C = 0 := by
    have hImEq5 := (h fun p => if p.1 = p.2 then (1 : ℤ) else 0).2
    rw [htwo] at hImEq5
    simp only [fixedPointImagPart, matrix_map_int_cast_self, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at hImEq5
    ext j k
    have hjk := congrArg (fun M => M j k) hImEq5
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hjk
    rw [Matrix.zero_apply]
    omega
  have hB : B = 0 := by
    rw [hC, add_zero] at hZeroLeft
    exact hZeroLeft
  refine ⟨hB, hC, hD, fun v => ?_⟩
  have hBlockZero3 := (h v).1
  simp only [fixedPointRealPart, matrix_map_int_cast_self, hB, hC, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    sub_zero] at hBlockZero3
  exact sub_eq_zero.mp hBlockZero3

private def realMatrixAddImaginaryIdentity (x : Fin g × Fin g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  (symmetrizedMatrix x).map (↑) + Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)

private lemma generic_point_mem_siegel (x : Fin g × Fin g → ℝ) : sourceSiegel (realMatrixAddImaginaryIdentity x) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · simp [realMatrixAddImaginaryIdentity, symmetrizedMatrix, hjk, Ne.symm hjk, add_comm]
  · have hImEq5 : (realMatrixAddImaginaryIdentity x).map Complex.im = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [realMatrixAddImaginaryIdentity, symmetrizedMatrix]
      · simp [realMatrixAddImaginaryIdentity, symmetrizedMatrix, hjk]
    rw [hImEq5]
    exact Matrix.PosDef.one

private lemma fixed_point_mul_denominator {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ≠ 0) (h : siegelAction γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * siegelDenominator γ τ := by
  unfold siegelAction at h
  by_cases hd : IsUnit (siegelDenominator γ τ).det
  · calc _ = (_ * (siegelDenominator γ τ)⁻¹) * siegelDenominator γ τ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      _ = τ * siegelDenominator γ τ := by rw [h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero] at h
    exact absurd h.symm hτ

private lemma fixed_point_real_imag_eq_zero (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) ℝ)
    (h : A.map (Int.cast : ℤ → ℂ) * (X.map (↑) + Complex.I • 1) + B.map Int.cast =
      (X.map (↑) + Complex.I • 1) *
        (C.map Int.cast * (X.map (↑) + Complex.I • 1) + D.map Int.cast)) :
    fixedPointRealPart A B C D X = 0 ∧ fixedPointImagPart A C D X = 0 := by
  let φ := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hcast : ∀ M : Matrix (Fin g) (Fin g) ℤ, M.map (Int.cast : ℤ → ℂ) = φ (M.map Int.cast) := by
    intro M
    ext j k
    simp [φ]
  have hX : X.map (↑) = φ X := rfl
  have key : φ (fixedPointRealPart A B C D X) + Complex.I • φ (fixedPointImagPart A C D X) = 0 := by
    rw [hcast, hcast, hcast, hcast, hX, ← sub_eq_zero] at h
    rw [← h]
    simp only [fixedPointRealPart, fixedPointImagPart, map_add, map_sub, map_mul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul,
      Complex.I_mul_I, Matrix.mul_assoc]
    module
  refine ⟨?_, ?_⟩ <;> ext j k
  · have := congrArg Complex.re (congrArg (fun M => M j k) key)
    simpa [φ] using this
  · have := congrArg Complex.im (congrArg (fun M => M j k) key)
    simpa [φ] using this

theorem exists_siegel_point_stabilizer_pm_one : existsTrivialStabilizerPoint := by
  intro g
  obtain ⟨x, hx⟩ := exists_algebraic_independent_real_family (Fin g × Fin g)
  refine ⟨realMatrixAddImaginaryIdentity x, generic_point_mem_siegel x, fun γ hγ hfix => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · left
    ext i
    rcases i with i | i <;> exact i.elim0
  have hτ : realMatrixAddImaginaryIdentity x ≠ 0 := by
    intro h0
    have := congrArg (fun M => (M ⟨0, hg⟩ ⟨0, hg⟩).im) h0
    simp [realMatrixAddImaginaryIdentity] at this
  have heq := fixed_point_mul_denominator hτ hfix
  have hBlockMatrix : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ = M.toBlocks₁₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ = M.toBlocks₁₂.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ = M.toBlocks₂₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ = M.toBlocks₂₂.map Int.cast :=
    fun M => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hTopLeft, h12, h21, hBottomRight⟩ := hBlockMatrix γ
  unfold siegelDenominator at heq
  rw [hTopLeft, h12, h21, hBottomRight] at heq
  obtain ⟨hBlockZero3, hImEq5⟩ := fixed_point_real_imag_eq_zero _ _ _ _ _ heq
  obtain ⟨hB, hC, hD, hcomm⟩ := block_constraints_of_fixed_identities _ _ _ _
    (fixed_point_identities_specialize hx _ _ _ _ hBlockZero3 hImEq5)
  have hA : γ.toBlocks₁₁ = γ.toBlocks₁₁ ⟨0, hg⟩ ⟨0, hg⟩ • 1 := by
    ext j k
    rw [scalar_entries_of_commute_symmetrized _ hcomm ⟨0, hg⟩ j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ.toBlocks₁₁ = c • 1 := ⟨_, hA⟩
  have hGammaScalar : γ = c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
    rw [hB, hC, hD, hc, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [SymplecticGroup.mem_iff, hGammaScalar, transpose_smul, transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hγ
  have hentry := congrArg (fun M => M (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) hγ
  simp only [Matrix.smul_apply, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hentry
  have hcc : c * c = 1 := by linear_combination -hentry
  rcases mul_self_eq_one_iff.mp hcc with h1 | h1
  · left
    rw [hGammaScalar, h1, one_smul]
  · right
    rw [hGammaScalar, h1, neg_smul, one_smul]

end ArithmeticCore.AbelianHeights2
