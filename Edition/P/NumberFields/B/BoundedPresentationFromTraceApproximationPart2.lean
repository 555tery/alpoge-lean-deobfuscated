/- Reading edition
Combines trace approximation, separating functionals and monomial house bounds to show
that generators of a ring of integers admit integral presentations with exponentially
bounded coefficients.
-/

import P.NumberFields.T.TraceDualApproximationFromMonomialsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.TraceDualApproximation
open NumberField Module ArithmeticCore.NumberFields

variable {F : Type} [Field F] [NumberField F]

theorem basis_repr_relation_of_embeddings {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * squarefreeMonomialDerivative (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (squarefreeMonomialDerivative s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (squarefreeMonomialDerivative s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have hWitness : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hIndexJ : ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (squarefreeMonomialDerivative s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (squarefreeMonomialDerivative s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have hEmbedEq5 : squarefreeMonomialDerivative (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
      simp [squarefree_monomial_derivative_empty, map_prod]
    simp only [RingHom.coe_coe] at hEmbedEq5 ⊢
    rw [hEmbedEq5, hIndexJ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have hVZero := Matrix.eq_zero_of_vecMul_eq_zero hE hWitness
  have hViZero : v i = 0 := congrFun hVZero i
  have : ((∑ J, ((ω.repr (squarefreeMonomialDerivative s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← hViZero]; push_cast; rfl
  exact_mod_cast this

theorem exists_linear_extension_of_coords (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem exists_functional_separating_subgroup (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := exists_linear_extension_of_coords (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have hYOnIntegers : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, hYOnIntegers]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem bounded_presentation_of_approx {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (hse : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (tolerance4 C matrixTracedHeight Λ : ℝ) (hErrPos2 : 0 < tolerance4) (hC : 0 ≤ C)
    (hExpPowEq : ∀ J, house ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) ≤ matrixTracedHeight)
    (hApprox46 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ tolerance4 →
      (∀ J, |(ξ J : ℝ) - Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (hErrorSmall : tolerance4 * (1 + C * matrixTracedHeight) < 1) (hKC : integerKernelApproximationStatement)
    (hPowExp2 : ((2 : ℝ) ^ r) ^ 2 / tolerance4 ≤ Real.exp Λ) (hDegExp : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    BoundedIntegralPresentation s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have hReprValue : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (value2 s c) i = ∑ J, c J * ω.repr (squarefreeMonomialDerivative s ∅ J) i := by
    intro c i
    simp only [value2, squarefree_monomial_derivative_empty, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have hCoordSumsZeroImp : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (squarefreeMonomialDerivative s ∅ J) i = 0) →
      value2 s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [hReprValue, h i, Finsupp.coe_zero, Pi.zero_apply]
  have hTraceValue : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((value2 s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) := by
    intro h c
    rw [value_coe_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, trace_intCast_mul]
  let subsetEquiv : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (squarefreeMonomialDerivative s ∅ (subsetEquiv.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → value2 s (k ∘ subsetEquiv) = 0 := by
    intro k hk
    refine hCoordSumsZeroImp _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp subsetEquiv]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M tolerance4 hErrPos2 (by
    intro ξ y hXiRelation k hk
    obtain ⟨Y, hY⟩ := exists_linear_extension_of_coords (fun i => y (eι i))
    have hYMatrixSum : ∀ J, Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (subsetEquiv J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, hExistsInt, hApprox47⟩ := hApprox46 Y (ξ ∘ subsetEquiv) tolerance4 hErrPos2.le le_rfl (fun J => by
      rw [hYMatrixSum]; exact hXiRelation (subsetEquiv J))
    choose m hm using fun J => hExistsInt (squarefreeMonomialDerivative s ∅ J)
    have heq : ∀ J, ξ (subsetEquiv J) = m J := by
      intro J
      have h1 := hApprox47 ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (subsetEquiv J) : ℝ) - Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)| ≤ tolerance4 := by
        rw [hYMatrixSum]; exact hXiRelation (subsetEquiv J)
      have h3 : ((Algebra.trace ℚ F (h * ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : tolerance4 * C * house ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) ≤ tolerance4 * C * matrixTracedHeight :=
        mul_le_mul_of_nonneg_left (hExpPowEq J) (by positivity)
      have h5 : |((ξ (subsetEquiv J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (subsetEquiv J) : ℝ) - m J|
            = |((ξ (subsetEquiv J) : ℝ) - Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)) +
                (Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have hXiSubMLtOne : |ξ (subsetEquiv J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 hXiSubMLtOne)
    have hWitness := hmul k hk
    have ht := hTraceValue h (k ∘ subsetEquiv)
    rw [hWitness] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ subsetEquiv) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have hDotMKZero : ∑ J, m J * (k ∘ subsetEquiv) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp subsetEquiv, ← hDotMKZero]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have hEmbeddingCriterion : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * squarefreeMonomialDerivative (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, value2 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, hKCondition, hKRelation⟩ := hK (x ∘ subsetEquiv.symm) (fun i => by
      have h1 := basis_repr_relation_of_embeddings s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp subsetEquiv]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ subsetEquiv, hmul k hKCondition, fun J => ?_⟩
    have h1 := hKRelation (subsetEquiv J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ hPowExp2)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, value2 s (c + c') = value2 s c + value2 s c' := by
    intro c c'
    simp [value2, add_mul, Finset.sum_add_distrib]
  have hValueSurjective : ∀ x : 𝓞 F, ∃ c, value2 s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => value2 s c
        map_zero' := by simp [value2]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, hYOnRange, hYAtPoint⟩ := exists_functional_separating_subgroup V.range x₀ hx₀
    have hmono : ∀ J, squarefreeMonomialDerivative s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, value2, Pi.single_apply]⟩
    choose ξ hξ using fun J => hYOnRange _ (hmono J)
    obtain ⟨h, hExistsInt, hApprox47⟩ := hApprox46 Y ξ 0 le_rfl hErrPos2.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := hExistsInt x₀
    refine hYAtPoint ⟨m, ?_⟩
    have h1 := hApprox47 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, hEmbeddingCriterion⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have hReindexSum : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hEntryAbsLe : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases hIndexJ : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := hIndexJ
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro subsetIndex _ hIndexNe; simp [Finset.map_inj, hIndexNe]
        · simp
      rw [this]; exact hc i J'
    · push_neg at hIndexJ
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [hIndexJ J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := hValueSurjective x
  have hEmbedEq5 : ∀ (φ : F →+* ℂ) J, squarefreeMonomialDerivative (fun i => φ (s i)) ∅ J = φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [squarefree_monomial_derivative_empty, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * squarefreeMonomialDerivative (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [hEmbedEq5]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, value_coe_eq_sum, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((value2 sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, hReindexSum i (fun J => φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [value_coe_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [coe_squarefree_monomial_derivative_map s sc e hse]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((value2 sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [eq_sum_trace_dual_left hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, hCoeffBound, hc₁⟩ := hEmbeddingCriterion (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, hCoeffBound, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have hHouseBPrimeLe : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (abs_trace_le_finrank_mul_house _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hHouseBPrimeLe (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hEntryAbsLe i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right hDegExp hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem monomial_union_of_disjoint {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((squarefreeMonomialDerivative s ∅ (A ∪ B) : 𝓞 F) : F) = ((squarefreeMonomialDerivative s ∅ A : 𝓞 F) : F) * ((squarefreeMonomialDerivative s ∅ B : 𝓞 F) : F) := by
  simp [squarefree_monomial_derivative_empty, Finset.prod_union hAB]

theorem house_value_le_sum {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((value2 t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((squarefreeMonomialDerivative t ∅ J : 𝓞 F) : F) := by
  rw [value_coe_eq_sum]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem near_integral_trace_of_bounds {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (hCoeffOne4 : ∀ j, s (e₁ j) = sc j)
    (restrictedCoeffs : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (hCoeffThree : ∀ j, s (e₃ j) = restrictedCoeffs j)
    (coeffFour : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (hCoeffFour : ∀ j, s (e₄ j) = coeffFour j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hValHouseLe : ∀ i, house ((value2 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : hasIntegralTracePairings (fun i => value2 sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (hApproxProp : nearTraceDual (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (coeffBound7 uniformHeightOrSubspace TowerBounded : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - value2 restrictedCoeffs cf ∧ ∀ J, |(cf J : ℝ)| ≤ coeffBound7)
    (hHT : ∀ J, house ((squarefreeMonomialDerivative restrictedCoeffs ∅ J : 𝓞 F) : F) ≤ uniformHeightOrSubspace)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, value2 coeffFour (ci i) * value2 sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ TowerBounded ∧
      ∀ i J, |(ci i J : ℝ)| ≤ TowerBounded * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * coeffBound7 * η + finrank ℚ F * 2 ^ a₄ *
        (TowerBounded * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * coeffBound7 * uniformHeightOrSubspace))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * TowerBounded := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have hInfBoundNonneg : 0 ≤ TowerBounded := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ coeffBound7 := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have hHouseBoundNonneg : 0 ≤ uniformHeightOrSubspace := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • value2 sc (c i)
  have hRemainderEqSub : ((x' : 𝓞 F) : F) = (x : F) - ∑ i, ((⌊q i⌋ : ℤ) : ℚ) • ((value2 sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have hRemainderFracSum : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((value2 sc (c i) : 𝓞 F) : F) := by
    rw [hRemainderEqSub]
    conv_lhs => enter [1]; rw [eq_sum_trace_dual_left hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hRemainderHouseLe : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [hRemainderFracSum]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((value2 sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (house_rat_smul_le _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((value2 sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (hValHouseLe i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have hTraceSplit : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((value2 sc (c i) : 𝓞 F) : F) := by
      rw [hRemainderEqSub]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, trace_intCast_mul, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, hZOneBound, hci⟩ := hinf z
  obtain ⟨δ, hδ, hDeltaApprox⟩ := hApproxProp
  have hFixedHouseLe : house ((value2 restrictedCoeffs cf : 𝓞 F) : F) ≤ 2 ^ a₃ * coeffBound7 * uniformHeightOrSubspace := by
    refine (house_value_le_sum restrictedCoeffs cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((squarefreeMonomialDerivative restrictedCoeffs ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), coeffBound7 * uniformHeightOrSubspace :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * coeffBound7 * uniformHeightOrSubspace := by simp [Finset.card_univ]; ring
  have hHouseAZLe : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * coeffBound7 * uniformHeightOrSubspace := by
    rw [← hz]
    have e1 : ((x' - value2 restrictedCoeffs cf : 𝓞 F) : F) = (x' : F) + ((-1 : ℤ) : F) * ((value2 restrictedCoeffs cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add hRemainderHouseLe ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using hFixedHouseLe
  set coeffBound := TowerBounded * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * coeffBound7 * uniformHeightOrSubspace)) with hTailBoundDef
  have hCoeffAbsLe : ∀ i J, |(ci i J : ℝ)| ≤ coeffBound := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) hInfBoundNonneg)
  have hCoeffBoundNonneg : 0 ≤ coeffBound := (abs_nonneg _).trans (hCoeffAbsLe ⟨0, Module.finrank_pos⟩ ∅)
  have hRemainderDecomp : x' = value2 restrictedCoeffs cf + (∑ i, value2 coeffFour (ci i) * value2 sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have hFixedValueSum : ((value2 restrictedCoeffs cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((squarefreeMonomialDerivative s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [value_coe_eq_sum]
    simp_rw [coe_squarefree_monomial_derivative_map s restrictedCoeffs e₃ hCoeffThree]
  have hProductSumCast : ((∑ i, value2 coeffFour (ci i) * value2 sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) * ((squarefreeMonomialDerivative s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, value_coe_eq_sum, value_coe_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [monomial_union_of_disjoint s hd, coe_squarefree_monomial_derivative_map s coeffFour e₄ hCoeffFour, coe_squarefree_monomial_derivative_map s sc e₁ hCoeffOne4]
    ring
  obtain ⟨hDeltaBound, hDeltaAtZ⟩ := hδ z₁
  simp only [id] at hDeltaAtZ
  have hFixedTrace := trace_combination_error_le s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := trace_combination_error_le s h ξ η hξ (fun k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← hFixedValueSum] at hFixedTrace
  rw [← hProductSumCast] at E2
  have hTraceErrorLe : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤ finrank ℚ F * ε * TowerBounded := by
    refine (abs_trace_le_finrank_mul_house _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul hDeltaApprox hZOneBound (house_nonneg _) ((house_nonneg _).trans hDeltaApprox)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * coeffBound7 := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), coeffBound7 := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * coeffBound7 := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * coeffBound * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), coeffBound * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (hCoeffAbsLe _ _) (hc _ _) (abs_nonneg _) hCoeffBoundNonneg
      _ = _ := by simp [Finset.card_univ]; ring
  have hRemainderTraceEq : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((value2 restrictedCoeffs cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value2 coeffFour (ci i) * value2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [hRemainderDecomp]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + hDeltaBound, ?_⟩
  rw [hTraceSplit, hRemainderTraceEq, hDeltaAtZ]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((value2 restrictedCoeffs cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value2 coeffFour (ci i) * value2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((hDeltaBound : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + hDeltaBound : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((value2 restrictedCoeffs cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, value2 coeffFour (ci i) * value2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end ArithmeticCore.NumberFields.TraceDualApproximation
