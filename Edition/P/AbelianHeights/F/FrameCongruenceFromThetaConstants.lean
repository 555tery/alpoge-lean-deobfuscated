/- Reading edition
Studies the congruence action P X Pᵀ on symmetric coordinates, computes its determinant as
det P to the power g+1, differentiates Möbius actions and theta lines, and assembles a
frame congruence statement.
-/

module
public import P.AbelianHeights.T.ThetaTransformationLawStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Filter Topology

variable {g : ℕ}

private def diagWeight2 (p : SymmetricIndex g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def symmetricCoord2 (p : SymmetricIndex g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  diagWeight2 p * X p.1.1 p.1.2

private lemma symmetricCoord_sum_smul {ι : Type} (s : Finset ι) (p : SymmetricIndex g) (c : ι → ℂ)
    (X : ι → Matrix (Fin g) (Fin g) ℂ) :
    symmetricCoord2 p (∑ i ∈ s, c i • X i) = ∑ i ∈ s, c i * symmetricCoord2 p (X i) := by
  simp only [symmetricCoord2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma symmetricCoord_direction (p q : SymmetricIndex g) :
    symmetricCoord2 p (symmetricDirection q) = if p = q then 1 else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  simp only [symmetricCoord2, diagWeight2, symmetricDirection, Matrix.add_apply, Matrix.single_apply,
    Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h : c = d
    · subst h; norm_num
    · simp [h, Ne.symm h]
  · have h2 : ¬ (a = c ∧ b = d) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    by_cases h3 : d = a ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h3
      have : c = d := le_antisymm hcd hab
      subst this; simp at h1
    · simp [h1, h2, h3]

private lemma sum_symmetricCoord_smul_direction2 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : SymmetricIndex g, symmetricCoord2 p X • symmetricDirection p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : SymmetricIndex g)]
  · simp only [Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single_apply,
      symmetricCoord2, diagWeight2, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ hNonzero
    simp only [Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact hNonzero (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact hNonzero (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private def congruenceActionMatrix (P : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (SymmetricIndex g) (SymmetricIndex g) ℂ :=
  Matrix.of fun p q => symmetricCoord2 p (P * symmetricDirection q * Pᵀ)

private lemma symmetric_direction_is_symm (p : SymmetricIndex g) : (symmetricDirection p).IsSymm := by
  simp [Matrix.IsSymm, symmetricDirection, Matrix.transpose_add, Matrix.transpose_single, add_comm]

private lemma isSymm_mul_mul_transpose (P : Matrix (Fin g) (Fin g) ℂ) {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : (P * X * Pᵀ).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul, hX.eq, Matrix.mul_assoc]

private lemma congruenceActionMatrix_mul (P Q : Matrix (Fin g) (Fin g) ℂ) :
    congruenceActionMatrix (P * Q) = congruenceActionMatrix P * congruenceActionMatrix Q := by
  ext p q
  have hQ := sum_symmetricCoord_smul_direction2 (isSymm_mul_mul_transpose Q (symmetric_direction_is_symm q))
  have : P * Q * symmetricDirection q * (P * Q)ᵀ = P * (Q * symmetricDirection q * Qᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [congruenceActionMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [this]
  calc symmetricCoord2 p (P * (Q * symmetricDirection q * Qᵀ) * Pᵀ)
      = symmetricCoord2 p (∑ r, symmetricCoord2 r (Q * symmetricDirection q * Qᵀ) •
          (P * symmetricDirection r * Pᵀ)) := by
        congr 1
        conv_lhs => rw [← hQ]
        simp [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        rw [symmetricCoord_sum_smul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma congruenceActionMatrix_one : congruenceActionMatrix (1 : Matrix (Fin g) (Fin g) ℂ) = 1 := by
  ext p q
  simp [congruenceActionMatrix, symmetricCoord_direction, Matrix.one_apply]

private lemma congruenceActionMatrix_diagonal (d : Fin g → ℂ) :
    congruenceActionMatrix (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext p q
  have := symmetricCoord_direction p q
  simp only [symmetricCoord2] at this
  simp only [congruenceActionMatrix, Matrix.of_apply, symmetricCoord2, Matrix.diagonal_transpose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply]
  calc diagWeight2 p * (d p.1.1 * symmetricDirection q p.1.1 p.1.2 * d p.1.2)
      = d p.1.1 * d p.1.2 * (diagWeight2 p * symmetricDirection q p.1.1 p.1.2) := by ring
    _ = _ := by rw [this]; split_ifs <;> simp_all

private lemma det_congruenceAction_transvection {i j : Fin g} (hij : i ≠ j) (c : ℂ) :
    (congruenceActionMatrix (transvection i j c)).det = 1 := by
  let D : ℂ → ℂ := fun c => (congruenceActionMatrix (transvection i j c)).det
  let Λ : Matrix (Fin g) (Fin g) ℂ := diagonal fun k => if k = i then 2 else 1
  have hcomm : Λ * transvection i j c = transvection i j (2 * c) * Λ := by
    ext a b
    simp only [Λ, transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hij, Ne.symm hij]
    · simp only [h1, ite_false, add_zero]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
  have hΛ : (congruenceActionMatrix Λ).det ≠ 0 := by
    rw [congruenceActionMatrix_diagonal, det_diagonal]
    refine Finset.prod_ne_zero_iff.2 fun p _ => mul_ne_zero ?_ ?_ <;>
      · split_ifs <;> norm_num
  have h2 : D (2 * c) = D c := by
    have := congr_arg (fun M => (congruenceActionMatrix M).det) hcomm
    simp only [congruenceActionMatrix_mul, det_mul] at this
    exact (mul_left_cancel₀ hΛ (this.trans (mul_comm _ _))).symm
  have hsq : D (2 * c) = D c * D c := by
    simp only [D, ← det_mul, ← congruenceActionMatrix_mul, transvection_mul_transvection_same i j hij, two_mul]
  have hinv : D c * D (-c) = 1 := by
    simp only [D, ← det_mul, ← congruenceActionMatrix_mul, transvection_mul_transvection_same i j hij,
      add_neg_cancel, transvection_zero, congruenceActionMatrix_one, det_one]
  have hNonzero : D c ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  have : D c * D c = D c * 1 := by rw [← hsq, h2, mul_one]
  exact mul_left_cancel₀ hNonzero this

private lemma prod_symmetric_index_eq_prod_pow (d : Fin g → ℂ) :
    ∏ p : SymmetricIndex g, (d p.1.1 * d p.1.2) = (∏ i, d i) ^ (g + 1) := by
  rw [Finset.prod_mul_distrib]
  have hs : ∀ x : Fin g × Fin g, x ∈ Finset.univ.filter (fun x : Fin g × Fin g => x.1 ≤ x.2) ↔
      x.1 ≤ x.2 := by simp
  have h1 : ∏ p : SymmetricIndex g, d p.1.1 = ∏ i, d i ^ (g - i : ℕ) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => i ≤ k) = Finset.Ici i by ext; simp, Fin.card_Ici]
  have h2 : ∏ p : SymmetricIndex g, d p.1.2 = ∏ i, d i ^ ((i : ℕ) + 1) := by
    rw [← Finset.prod_subtype _ hs (fun x => d x.2), Finset.prod_filter, Fintype.prod_prod_type,
      Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k : Fin g => k ≤ i) = Finset.Iic i by ext; simp, Fin.card_Iic]
  rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 1
  have := i.isLt
  omega

private lemma card_symmetric_index2 : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := by
    intro b
    rw [← Finset.card_filter,
      show Finset.univ.filter (fun k : Fin g => k ≤ b) = Finset.Iic b by ext; simp,
      Fin.card_Iic]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) g]
  have := Finset.sum_range_succ' (fun i : ℕ => i) g
  rw [Finset.sum_range_id] at this
  simp only [add_zero, Nat.add_sub_cancel] at this
  rw [← this, mul_comm]

private lemma det_congruenceActionMatrix (P : Matrix (Fin g) (Fin g) ℂ) :
    (congruenceActionMatrix P).det = P.det ^ (g + 1) := by
  refine Matrix.diagonal_transvection_induction
    (fun M => (congruenceActionMatrix M).det = M.det ^ (g + 1)) P ?_ ?_ ?_
  · intro d _
    rw [congruenceActionMatrix_diagonal, det_diagonal, det_diagonal, prod_symmetric_index_eq_prod_pow]
  · intro t
    show (congruenceActionMatrix (transvection t.i t.j t.c)).det = (transvection t.i t.j t.c).det ^ (g + 1)
    rw [det_congruenceAction_transvection t.hij, det_transvection_of_ne _ _ t.hij, one_pow]
  · intro A B hA hB
    rw [congruenceActionMatrix_mul, det_mul, det_mul, hA, hB, mul_pow]

private lemma eventually_posDef_near {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∀ᶠ Z in 𝓝 Y, ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Z *ᵥ x := by
  have hF : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hK := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := Y) (P := fun Z x => 0 < x ⬝ᵥ Z *ᵥ x) fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have : 0 < x ⬝ᵥ Y *ᵥ x := by simpa using hY.dotProduct_mulVec_pos hx0
      exact (hF.tendsto (Y, x)).eventually (lt_mem_nhds this)
  filter_upwards [hK] with Z hDataZ x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h := hDataZ _ hu
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h
  rw [← mul_assoc] at h
  exact pos_of_mul_pos_right h (by positivity)

private lemma isHermitian_im_of_isSymm {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    (X.map Complex.im).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hX.apply i j]

private lemma mem_positive_imaginary_part_of_siegel {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : sourceSiegel σ) :
    σ ∈ positiveImaginarySymmetricPart g := by
  have h : (σ + σᵀ).map Complex.im = (2 : ℝ) • σ.map Complex.im := by
    rw [hσ.1.eq]; ext i j; simp [two_mul]
  show ((σ + σᵀ).map Complex.im).PosDef
  rw [h]
  exact hσ.2.smul (by norm_num)

private lemma symPosImag_mem_nhds {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positiveImaginarySymmetricPart g) :
    {x : Fin g → Fin g → ℂ | Matrix.of x ∈ positiveImaginarySymmetricPart g} ∈ 𝓝 (Matrix.of.symm σ) := by
  let F : (Fin g → Fin g → ℂ) → Matrix (Fin g) (Fin g) ℝ :=
    fun x => (Matrix.of x + (Matrix.of x)ᵀ).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  have := (hF.tendsto (Matrix.of.symm σ)).eventually (eventually_posDef_near hσ)
  filter_upwards [this] with x hx
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_im_of_isSymm (Matrix.isSymm_add_transpose_self _)) fun v hWitness => by simpa using hx v hWitness

private lemma eventually_source_siegel_add_smul {τ E : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (hE : E.IsSymm) : ∀ᶠ t : ℂ in 𝓝 0, sourceSiegel (τ + t • E) := by
  let F : ℂ → Matrix (Fin g) (Fin g) ℝ := fun t => (τ + t • E).map Complex.im
  have hF : Continuous F := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [F, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = τ.map Complex.im := by simp [F]
  have hT := hF.tendsto 0
  rw [h0] at hT
  filter_upwards [hT.eventually (eventually_posDef_near hτ.2)] with t ht
  have hS : (τ + t • E).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hτ.1.eq, hE.eq]
  exact ⟨hS, Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_im_of_isSymm hS)
    fun v hWitness => by simpa using ht v hWitness⟩

private lemma differentiableAt_inv_affine_entry {B₀ B₁ : Matrix (Fin g) (Fin g) ℂ} (h : B₀.det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) 0 := by
  let B : Matrix (Fin g) (Fin g) (Polynomial ℂ) :=
    B₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • B₁.map Polynomial.C
  have hB : ∀ t : ℂ, (Polynomial.evalRingHom t).mapMatrix B = B₀ + t • B₁ := by
    intro t; ext a b; simp [B]; ring
  have hDetOne5 : ∀ t : ℂ, (B₀ + t • B₁).det = B.det.eval t := by
    intro t; rw [← hB t, ← RingHom.map_det]; rfl
  have hadj : ∀ t : ℂ, (B₀ + t • B₁).adjugate i j = (B.adjugate i j).eval t := by
    intro t; rw [← hB t, ← RingHom.map_adjugate]; rfl
  have : (fun t : ℂ => (B₀ + t • B₁)⁻¹ i j) =
      fun t => (B.det.eval t)⁻¹ * (B.adjugate i j).eval t := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', hDetOne5, hadj]
  rw [this]
  refine ((B.det.differentiableAt (x := (0 : ℂ))).inv ?_).mul
    ((B.adjugate i j).differentiableAt (x := (0 : ℂ)))
  rw [← hDetOne5]
  simpa using h

private lemma hasDerivAt_matrix_mul {F G : ℂ → Matrix (Fin g) (Fin g) ℂ}
    {F' G' : Matrix (Fin g) (Fin g) ℂ}
    (hF : HasDerivAt (fun t => Matrix.of.symm (F t)) (Matrix.of.symm F') 0)
    (hG : HasDerivAt (fun t => Matrix.of.symm (G t)) (Matrix.of.symm G') 0) :
    HasDerivAt (fun t => Matrix.of.symm (F t * G t)) (Matrix.of.symm (F' * G 0 + F 0 * G')) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.of_symm_apply, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hF i) k
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hG k) j
  simp only [Matrix.of_symm_apply] at h1 h2
  exact h1.mul h2

private lemma hasDerivAt_mobius_action {τ C E A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hC : C.IsSymm) (hADef : A = C * τ + 1) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm ((τ + t • E) * (C * (τ + t • E) + 1)⁻¹))
      (Matrix.of.symm ((A⁻¹)ᵀ * E * A⁻¹)) 0 := by
  have hDetUnit : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hR : ∀ t : ℂ, C * (τ + t • E) + 1 = A + t • (C * E) := by
    intro t; rw [hADef, Matrix.mul_add, Matrix.mul_smul]; abel
  let ψ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun t => (τ + t • E) * (C * (τ + t • E) + 1)⁻¹
  have hdiff : DifferentiableAt ℂ (fun t => Matrix.of.symm (ψ t)) 0 := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    simp only [ψ, hR, Matrix.of_symm_apply, Matrix.mul_apply]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have h1 : DifferentiableAt ℂ (fun t : ℂ => (τ + t • E) i k) 0 := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    exact h1.mul (differentiableAt_inv_affine_entry hA k j)
  have hψ' : HasDerivAt (fun t => Matrix.of.symm (ψ t))
      (Matrix.of.symm (Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0))) 0 :=
    hdiff.hasDerivAt
  set X := Matrix.of (deriv (fun t => Matrix.of.symm (ψ t)) 0) with hLiftEq
  have hDerivDet : HasDerivAt (fun t : ℂ => Matrix.of.symm (C * (τ + t • E) + 1))
      (Matrix.of.symm (C * E)) 0 := by
    simp only [hR]
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm (C * E))).const_add
      (Matrix.of.symm A)
    rw [one_smul] at this
    exact this
  have hAux2 := hasDerivAt_matrix_mul hψ' hDerivDet
  have hc : Continuous fun t : ℂ => (C * (τ + t • E) + 1).det := by
    simp only [hR]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have homogeneousEvaluation : (fun t => Matrix.of.symm (ψ t * (C * (τ + t • E) + 1))) =ᶠ[𝓝 0]
      fun t => Matrix.of.symm (τ + t • E) := by
    filter_upwards [hc.continuousAt.eventually_ne (by simpa [← hADef] using hA)] with t ht
    simp only [ψ, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 ht),
      Matrix.mul_one]
  have hDerivAffine : HasDerivAt (fun t : ℂ => Matrix.of.symm (τ + t • E)) (Matrix.of.symm E) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm τ)
    rw [one_smul] at this
    exact this
  have hUnique := hAux2.unique (hDerivAffine.congr_of_eventuallyEq homogeneousEvaluation)
  have hX : X * A + τ * A⁻¹ * (C * E) = E := by
    have := Matrix.of.symm.injective hUnique
    simpa [ψ, ← hADef] using this
  have hT : (A⁻¹)ᵀ = 1 - τ * A⁻¹ * C := by
    rw [Matrix.transpose_nonsing_inv]
    have hATrans : Aᵀ = τ * C + 1 := by
      rw [hADef]; simp [Matrix.transpose_add, Matrix.transpose_mul, hτ.eq, hC.eq]
    rw [hATrans]
    refine Matrix.inv_eq_left_inv ?_
    have key : τ * A⁻¹ * C * (τ * C + 1) = τ * C := by
      calc τ * A⁻¹ * C * (τ * C + 1) = τ * (A⁻¹ * (C * τ + 1)) * C := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one]
        _ = τ * C := by rw [← hADef, Matrix.nonsing_inv_mul _ hDetUnit, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, key, add_sub_cancel_left]
  have hXEq : X = (A⁻¹)ᵀ * E * A⁻¹ := by
    calc X = X * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.mul_one]
      _ = (E - τ * A⁻¹ * (C * E)) * A⁻¹ := by rw [eq_sub_of_add_eq hX]
      _ = (A⁻¹)ᵀ * E * A⁻¹ := by
          rw [hT]; simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [← hXEq]
  exact hψ'

private def borderedMatrix3 {n : Type} (a : ℂ) (u : n → ℂ) (B : Matrix n n ℂ) :
    Matrix (Option n) (Option n) ℂ :=
  Matrix.of fun x y => x.elim (y.elim a u) fun p => y.elim 0 fun q => B p q

private lemma det_borderedMatrix2 {n : Type} [Fintype n] [DecidableEq n] (a : ℂ) (u : n → ℂ)
    (B : Matrix n n ℂ) : (borderedMatrix3 a u B).det = a * B.det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} n)]
  have : Matrix.reindex (Equiv.optionEquivSumPUnit.{0} n) (Equiv.optionEquivSumPUnit.{0} n)
      (borderedMatrix3 a u B) =
      Matrix.fromBlocks B 0 (Matrix.of fun _ q => u q) (Matrix.of fun _ _ => a) := by
    ext (x | x) (y | y) <;> simp [borderedMatrix3]
  rw [this, Matrix.det_fromBlocks_zero₁₂, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  rfl

private def thetaConstantCoord (M : ℕ) (c : ThetaCharacteristic g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  thetaConstant M (Matrix.of x) c

private lemma differentiableAt_thetaConstantCoord (hThetaDiff2 : weightedThetaDifferentiability)
    (hThetaSeries : thetaWeightedSeriesIdentities) {M : ℕ} (c : ThetaCharacteristic g M) {σ : Matrix (Fin g) (Fin g) ℂ}
    (hσ : σ ∈ positiveImaginarySymmetricPart g) : DifferentiableAt ℂ (thetaConstantCoord M c) (Matrix.of.symm σ) := by
  have h : thetaConstantCoord M c = fun x => weightedThetaSeries M 1 (Matrix.of x) c := by
    funext x; exact (hThetaSeries g M (Matrix.of x) c).1
  rw [h]
  exact ((hThetaDiff2 g M 1 c).2.2.1).differentiableAt (symPosImag_mem_nhds hσ)

private lemma has_deriv_at_matrix_add_smul (σ E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (σ + t • E)) (Matrix.of.symm E) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.of.symm E)).const_add (Matrix.of.symm σ)
  rw [one_smul] at this
  exact this

private lemma hasDerivAt_theta_line (hThetaDiff2 : weightedThetaDifferentiability) (hThetaSeries : thetaWeightedSeriesIdentities)
    {M : ℕ} (c : ThetaCharacteristic g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positiveImaginarySymmetricPart g)
    (E : Matrix (Fin g) (Fin g) ℂ) :
    HasDerivAt (fun t : ℂ => thetaConstant M (σ + t • E) c)
      (fderiv ℂ (thetaConstantCoord M c) (Matrix.of.symm σ) (Matrix.of.symm E)) 0 :=
  (differentiableAt_thetaConstantCoord hThetaDiff2 hThetaSeries c hσ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_deriv_at_matrix_add_smul σ E) (by ext; simp)

private lemma normalized_theta_derivative_eq_fderiv_div (hThetaDiff2 : weightedThetaDifferentiability) (hThetaSeries : thetaWeightedSeriesIdentities)
    {M : ℕ} (c : ThetaCharacteristic g M) {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : σ ∈ positiveImaginarySymmetricPart g)
    (p : SymmetricIndex g) : normalizedThetaDerivative M σ c p =
      fderiv ℂ (thetaConstantCoord M c) (Matrix.of.symm σ) (Matrix.of.symm (symmetricDirection p)) /
        (2 * Real.pi * I) := by
  unfold normalizedThetaDerivative
  rw [(hasDerivAt_theta_line hThetaDiff2 hThetaSeries c hσ _).deriv]

private lemma clm_apply_symm_expand (F : (Fin g → Fin g → ℂ) →L[ℂ] ℂ) {Y : Matrix (Fin g) (Fin g) ℂ}
    (hY : Y.IsSymm) : F (Matrix.of.symm Y) =
      ∑ p, symmetricCoord2 p Y * F (Matrix.of.symm (symmetricDirection p)) := by
  conv_lhs => rw [← sum_symmetricCoord_smul_direction2 hY]
  have : Matrix.of.symm (∑ p, symmetricCoord2 p Y • symmetricDirection p) =
      ∑ p, symmetricCoord2 p Y • Matrix.of.symm (symmetricDirection p) := by
    ext i j; simp [Matrix.sum_apply, Finset.sum_apply]
  rw [this, map_sum]
  simp [map_smul]

theorem frame_congruence_from_constants_proof : frameCongruenceFromConstants := by
  intro hTAux hThetaDiff2 hThetaSeries hInvAux g M hM2 hMBound
  obtain ⟨L, hL, hLExists⟩ := hTAux g M hM2 hMBound
  refine ⟨L, hL, fun C hC hCAux2 τ hτ => ?_⟩
  obtain ⟨hunit, hSiegelAux, κ, hκ, hθ⟩ := hLExists C hC hCAux2 τ hτ
  refine ⟨hunit, hSiegelAux, κ, hκ, hθ, fun f => ?_⟩
  have hCs : (C.map (Int.cast : ℤ → ℂ)).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.transpose_map, hC.eq]
  generalize hMapEq48 : C.map (Int.cast : ℤ → ℂ) = GateVarIndex at hCs hunit hSiegelAux hκ hθ ⊢
  have hDetNe : (GateVarIndex * τ + 1).det ≠ 0 := hunit.ne_zero
  have hKappaNe : κ ≠ 0 := by
    rintro rfl; apply hDetNe; rw [← hκ]; ring
  obtain ⟨c₀, hc₀⟩ := hInvAux g M hM2 hMBound τ hτ
  have hTauIm := mem_positive_imaginary_part_of_siegel hτ
  have hSiegelIm := mem_positive_imaginary_part_of_siegel hSiegelAux
  have hTwoPiINe : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  let P : Matrix (Fin g) (Fin g) ℂ := ((GateVarIndex * τ + 1)⁻¹)ᵀ
  let derivShifted := fun c => fderiv ℂ (thetaConstantCoord M c) (Matrix.of.symm (τ * (GateVarIndex * τ + 1)⁻¹))
  let derivAtTau := fun c => fderiv ℂ (thetaConstantCoord M c) (Matrix.of.symm τ)
  have key : ∀ q : SymmetricIndex g, ∃ k : ℂ, ∀ c : ThetaCharacteristic g M,
      derivShifted c (Matrix.of.symm (P * symmetricDirection q * Pᵀ)) =
        k * thetaConstant M τ c + κ * derivAtTau c (Matrix.of.symm (symmetricDirection q)) := by
    intro q
    have hψ : ∀ c : ThetaCharacteristic g M, HasDerivAt (fun t : ℂ => thetaConstant M
        ((τ + t • symmetricDirection q) * (GateVarIndex * (τ + t • symmetricDirection q) + 1)⁻¹) c)
        (derivShifted c (Matrix.of.symm (P * symmetricDirection q * Pᵀ))) 0 := by
      intro c
      have h := hasDerivAt_mobius_action (E := symmetricDirection q) hτ.1 hCs rfl hDetNe
      have hP : P * symmetricDirection q * Pᵀ =
          ((GateVarIndex * τ + 1)⁻¹)ᵀ * symmetricDirection q * (GateVarIndex * τ + 1)⁻¹ := by
        simp only [P, Matrix.transpose_transpose]
      rw [hP]
      exact (differentiableAt_thetaConstantCoord hThetaDiff2 hThetaSeries c hSiegelIm).hasFDerivAt.comp_hasDerivAt_of_eq 0
        h (by rw [zero_smul, add_zero]; rfl)
    have hl : ∀ c : ThetaCharacteristic g M, HasDerivAt
        (fun t : ℂ => thetaConstant M (τ + t • symmetricDirection q) c)
        (derivAtTau c (Matrix.of.symm (symmetricDirection q))) 0 :=
      fun c => hasDerivAt_theta_line hThetaDiff2 hThetaSeries c hTauIm _
    have hden : thetaConstant M (τ + (0 : ℂ) • symmetricDirection q) c₀ ≠ 0 := by simpa using hc₀
    have hr := (hψ c₀).div (hl c₀) hden
    refine ⟨(derivShifted c₀ (Matrix.of.symm (P * symmetricDirection q * Pᵀ)) *
        thetaConstant M τ c₀ - thetaConstant M (τ * (GateVarIndex * τ + 1)⁻¹) c₀ *
        derivAtTau c₀ (Matrix.of.symm (symmetricDirection q))) / thetaConstant M τ c₀ ^ 2, fun c => ?_⟩
    have homogeneousEvaluation : (fun t : ℂ => thetaConstant M
        ((τ + t • symmetricDirection q) * (GateVarIndex * (τ + t • symmetricDirection q) + 1)⁻¹) c) =ᶠ[𝓝 0]
        fun t => thetaConstant M
          ((τ + t • symmetricDirection q) * (GateVarIndex * (τ + t • symmetricDirection q) + 1)⁻¹) c₀ /
          thetaConstant M (τ + t • symmetricDirection q) c₀ *
          thetaConstant M (τ + t • symmetricDirection q) c := by
      filter_upwards [eventually_source_siegel_add_smul hτ (symmetric_direction_is_symm q),
        (hl c₀).continuousAt.eventually_ne hden] with t hS hNonzero
      obtain ⟨-, -, hCBound11, -, hFinal⟩ := hLExists C hC hCAux2 _ hS
      rw [hMapEq48] at hFinal
      rw [hFinal c, hFinal c₀]
      field_simp
    have h2 := (hψ c).unique ((hr.mul (hl c)).congr_of_eventuallyEq homogeneousEvaluation)
    rw [h2]
    simp only [Pi.div_apply, zero_smul, add_zero]
    rw [hθ c₀, mul_div_assoc, div_self hc₀, mul_one]
  choose k hk using key
  have hSumEq : ∀ (c : ThetaCharacteristic g M) (q : SymmetricIndex g),
      ∑ p, normalizedThetaDerivative M (τ * (GateVarIndex * τ + 1)⁻¹) c p * congruenceActionMatrix P p q =
        thetaConstant M τ c * (k q / (2 * Real.pi * I)) + normalizedThetaDerivative M τ c q * κ := by
    intro c q
    have e1 := clm_apply_symm_expand (derivShifted c) (isSymm_mul_mul_transpose P (symmetric_direction_is_symm q))
    have h := hk q c
    rw [e1] at h
    simp only [normalized_theta_derivative_eq_fderiv_div hThetaDiff2 hThetaSeries c hSiegelIm, normalized_theta_derivative_eq_fderiv_div hThetaDiff2 hThetaSeries c hTauIm,
      congruenceActionMatrix, Matrix.of_apply]
    have hs : ∑ p, fderiv ℂ (thetaConstantCoord M c) (Matrix.of.symm (τ * (GateVarIndex * τ + 1)⁻¹))
        (Matrix.of.symm (symmetricDirection p)) / (2 * Real.pi * I) *
          symmetricCoord2 p (P * symmetricDirection q * Pᵀ) =
        (∑ p, symmetricCoord2 p (P * symmetricDirection q * Pᵀ) *
          derivShifted c (Matrix.of.symm (symmetricDirection p))) / (2 * Real.pi * I) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => by simp only [derivShifted]; ring
    rw [hs, h]
    simp only [derivAtTau]
    ring
  let J : Matrix (Fin g) (Fin g) ℂ → Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ :=
    fun σ => Matrix.of fun s t => t.elim (thetaConstant M σ (f s)) fun p =>
      normalizedThetaDerivative M σ (f s) p
  have hJEq : J (τ * (GateVarIndex * τ + 1)⁻¹) * borderedMatrix3 1 (fun _ => 0) (congruenceActionMatrix P) =
      J τ * borderedMatrix3 κ (fun q => k q / (2 * Real.pi * I)) (diagonal fun _ => κ) := by
    ext s (_ | q)
    · simp [J, borderedMatrix3, Matrix.mul_apply, Fintype.sum_option, hθ, mul_comm]
    · simp only [J, borderedMatrix3, Matrix.mul_apply, Fintype.sum_option, Matrix.of_apply,
        Option.elim_none, Option.elim_some, mul_zero, zero_add, Matrix.diagonal_apply]
      rw [hSumEq (f s) q]
      simp
  have hDetOne5 := congr_arg Matrix.det hJEq
  rw [det_mul, det_mul, det_borderedMatrix2, det_borderedMatrix2, det_congruenceActionMatrix, det_diagonal,
    Finset.prod_const, Finset.card_univ, card_symmetric_index2] at hDetOne5
  have hP : P.det = (GateVarIndex * τ + 1).det⁻¹ := by
    simp only [P, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hP, ← hκ, one_mul] at hDetOne5
  have hW : thetaFrameDeterminant M (τ * (GateVarIndex * τ + 1)⁻¹) f =
      thetaFrameDeterminant M τ f * (κ * κ ^ (g * (g + 1) / 2)) * (κ ^ 2) ^ (g + 1) := by
    have : thetaFrameDeterminant M (τ * (GateVarIndex * τ + 1)⁻¹) f = (J (τ * (GateVarIndex * τ + 1)⁻¹)).det := rfl
    rw [this, show thetaFrameDeterminant M τ f = (J τ).det from rfl]
    rw [← hDetOne5, mul_assoc, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero 2 hKappaNe), one_pow, mul_one]
  rw [hW, thetaFrameExponent]
  ring

end ArithmeticCore.AbelianHeights2
