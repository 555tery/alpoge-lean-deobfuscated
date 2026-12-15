/- Reading edition
Shows that a symmetric real form with positive integral minimum admits a unimodular basis
whose diagonal values multiply to at most (4/3)^{k(k−1)/2}·det B, by Schur complement
induction and rounding.
-/

module
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

@[expose] public section

namespace ArithmeticResults

open Matrix Finset

private noncomputable def quadraticForm {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  x ⬝ᵥ B *ᵥ x

private def castIntVec {k : ℕ} (v : Fin k → ℤ) : Fin k → ℝ := fun i => (v i : ℝ)

private def IntegralMinAtLeast {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) : Prop :=
  ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ quadraticForm B (castIntVec v)

private lemma double_sum_eq_eval_quadratic_form {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℤ) :
    ∑ i, ∑ j, B i j * (v i : ℝ) * (v j : ℝ) = quadraticForm B (castIntVec v) := by
  simp only [quadraticForm, dotProduct, mulVec, castIntVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma eval_quadratic_form_congr_transpose {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (U : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) :
    quadraticForm (U.map (Int.castRingHom ℝ) * B * (U.map (Int.castRingHom ℝ))ᵀ) (castIntVec w) =
      quadraticForm B (castIntVec (Uᵀ *ᵥ w)) := by
  have hw : castIntVec (Uᵀ *ᵥ w) = (U.map (Int.castRingHom ℝ))ᵀ *ᵥ castIntVec w := by
    funext i
    rw [show castIntVec w = ⇑(Int.castRingHom ℝ) ∘ w from rfl]
    simpa [castIntVec, transpose_map] using RingHom.map_mulVec (Int.castRingHom ℝ) Uᵀ w i
  rw [hw, quadraticForm, quadraticForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

private lemma mul_row_eq_transpose_mulVec {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℤ) (l : Fin k) :
    (V * U) l = Uᵀ *ᵥ V l := by
  funext m
  simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private lemma transpose_mulVec_ne_zero {k : ℕ} (U : GL (Fin k) ℤ) {w : Fin k → ℤ} (hw : w ≠ 0) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w ≠ 0 := by
  intro h
  apply hw
  have h1 : ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w) = w := by
    rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      transpose_one, one_mulVec]
  rw [← h1, h, mulVec_zero]

private lemma transpose_mulVec_inv_cancel {k : ℕ} (U : GL (Fin k) ℤ) (v : Fin k → ℤ) :
    (U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ
      (((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    transpose_one, one_mulVec]

private lemma unimodular_det_mul_self_eq_one {k : ℕ} (U : GL (Fin k) ℤ) :
    ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) = 1 := by
  have h : IsUnit (U : Matrix (Fin k) (Fin k) ℤ).det :=
    (isUnit_iff_isUnit_det _).mp U.isUnit
  rcases Int.isUnit_iff.mp h with h | h <;> simp [h]

private noncomputable def unimodularCongr {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ) * B *
    ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ))ᵀ

private lemma eval_unimodular_congr {k : ℕ} (U : GL (Fin k) ℤ) (B : Matrix (Fin k) (Fin k) ℝ)
    (w : Fin k → ℤ) :
    quadraticForm (unimodularCongr U B) (castIntVec w) =
      quadraticForm B (castIntVec ((U : Matrix (Fin k) (Fin k) ℤ)ᵀ *ᵥ w)) :=
  eval_quadratic_form_congr_transpose B U w

private lemma unimodular_congr_preserves_min {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} {μ : ℝ} (U : GL (Fin k) ℤ)
    (hB : B.IsSymm) (hμ : IntegralMinAtLeast B μ) :
    (unimodularCongr U B).IsSymm ∧ (unimodularCongr U B).det = B.det ∧ IntegralMinAtLeast (unimodularCongr U B) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [unimodularCongr, IsSymm, transpose_mul, transpose_transpose, hB.eq, Matrix.mul_assoc]
  · have hd : ((U : Matrix (Fin k) (Fin k) ℤ).map (Int.castRingHom ℝ)).det =
        ((U : Matrix (Fin k) (Fin k) ℤ).det : ℝ) := (RingHom.map_det _ _).symm
    simp only [unimodularCongr, det_mul, det_transpose, hd]
    linear_combination B.det * unimodular_det_mul_self_eq_one U
  · intro w hw
    rw [eval_unimodular_congr]
    exact hμ _ (transpose_mulVec_ne_zero U hw)

private def firstRowTail {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun j => B 0 j.succ

private noncomputable def schurComplement {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B i.succ j.succ - B 0 i.succ * B 0 j.succ / B 0 0

private lemma cast_fin_cons {n : ℕ} (x : ℤ) (y : Fin n → ℤ) :
    castIntVec (Fin.cons x y : Fin (n + 1) → ℤ) = Fin.cons (x : ℝ) (castIntVec y) := by
  funext i
  cases i using Fin.cases <;> rfl

private lemma eval_quadratic_form_complete_square {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsSymm)
    (h0 : B 0 0 ≠ 0) (x : ℝ) (y : Fin n → ℝ) :
    quadraticForm B (Fin.cons x y) =
      B 0 0 * (x + firstRowTail B ⬝ᵥ y / B 0 0) ^ 2 + quadraticForm (schurComplement B) y := by
  have hsym : ∀ i : Fin n, B i.succ 0 = B 0 i.succ := fun i => hB.apply 0 i.succ
  have key : quadraticForm (schurComplement B) y =
      ∑ i, y i * ∑ j, B i.succ j.succ * y j - (firstRowTail B ⬝ᵥ y) ^ 2 / B 0 0 := by
    have hsq : (firstRowTail B ⬝ᵥ y) ^ 2 / B 0 0 =
        ∑ i, y i * ∑ j, B 0 i.succ * B 0 j.succ / B 0 0 * y j := by
      rw [sq, dotProduct, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [firstRowTail]; ring
    rw [hsq, ← Finset.sum_sub_distrib, quadraticForm, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    simp only [mulVec, dotProduct, schurComplement, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : quadraticForm B (Fin.cons x y) = B 0 0 * x ^ 2 + 2 * x * (firstRowTail B ⬝ᵥ y) +
      ∑ i, y i * ∑ j, B i.succ j.succ * y j := by
    simp only [quadraticForm, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      hsym, mul_add, Finset.sum_add_distrib, firstRowTail]
    have h3 : ∑ i, y i * (B 0 i.succ * x) = x * ∑ i, B 0 i.succ * y i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    ring
  rw [e1, key]
  field_simp
  ring

private lemma det_eq_corner_mul_schur_det {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) (h0 : B 0 0 ≠ 0) : B.det = B 0 0 * (schurComplement B).det := by
  let c : Fin (n + 1) → ℝ := Fin.cons 0 fun i => -(B i.succ 0 / B 0 0)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j => B i j + c i * B 0 j
  have hA : A.det = B.det := det_eq_of_forall_row_eq_smul_add_const c 0 rfl fun i j => rfl
  rw [← hA, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, A i.succ 0 = 0 := fun i => by
    simp only [A, c, of_apply, Fin.cons_succ]
    field_simp
    ring
  have hs : A.submatrix Fin.succ Fin.succ = schurComplement B := by
    ext i j
    simp only [A, c, schurComplement, submatrix_apply, of_apply, Fin.cons_succ, hB.apply 0 i.succ]
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hs,
    Fin.val_zero, pow_zero, one_mul, A, c, of_apply, Fin.cons_zero]

private lemma schur_complement_isSymm {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B.IsSymm) : (schurComplement B).IsSymm := by
  ext i j
  simp only [schurComplement, transpose_apply, of_apply, hB.apply i.succ j.succ]
  ring

private lemma sq_round_neg_add_le_quarter (t : ℝ) : ((round (-t) : ℝ) + t) ^ 2 ≤ 1 / 4 := by
  have h2 := abs_sub_round (-t)
  rw [← abs_neg] at h2
  have h4 : |(round (-t) : ℝ) + t| ≤ 1 / 2 := by
    convert h2 using 2
    ring
  rw [← sq_abs]
  nlinarith [abs_nonneg ((round (-t) : ℝ) + t)]

private lemma schur_complement_min_bound {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (h0 : 0 < B 0 0) (hμ : IntegralMinAtLeast B μ) :
    IntegralMinAtLeast (schurComplement B) (μ - B 0 0 / 4) := by
  intro y hy
  have hWitness : (Fin.cons (round (-(firstRowTail B ⬝ᵥ castIntVec y / B 0 0))) y : Fin (n + 1) → ℤ) ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa using congrFun h i.succ
  have h1 := hμ _ hWitness
  rw [cast_fin_cons, eval_quadratic_form_complete_square hB h0.ne'] at h1
  have h2 := sq_round_neg_add_le_quarter (firstRowTail B ⬝ᵥ castIntVec y / B 0 0)
  nlinarith

private lemma eval_first_basis_vector {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    quadraticForm B (castIntVec (Fin.cons 1 0 : Fin (n + 1) → ℤ)) = B 0 0 := by
  simp [quadraticForm, dotProduct, mulVec, Fin.sum_univ_succ, castIntVec]

private lemma exists_unimodular_first_row_multiple {n : ℕ} (v : Fin (n + 1) → ℤ) (hWitness : v ≠ 0) :
    ∃ (U : GL (Fin (n + 1)) ℤ) (g : ℤ), v = g • (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 := by
  classical
  obtain ⟨r, bM, bN, f, a, snf⟩ :=
    (Submodule.span ℤ {v}).smithNormalForm (Pi.basisFun ℤ (Fin (n + 1)))
  have hr : r ≤ 1 := by
    have h1 := Module.finrank_eq_card_basis bN
    have h2 := finrank_span_le_card (R := ℤ) ({v} : Set (Fin (n + 1) → ℤ))
    simp only [Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2
    omega
  have hV5 : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
  have hsum := congrArg Subtype.val (bN.sum_repr ⟨v, hV5⟩)
  obtain _ | _ | r := r
  · simp at hsum
    exact absurd hsum.symm hWitness
  · rw [Fin.sum_univ_one, Submodule.coe_smul, snf, smul_smul] at hsum
    let bM' := bM.reindex (Equiv.swap 0 (f 0))
    let T := (Pi.basisFun ℤ (Fin (n + 1))).toMatrix bM'
    have hT : IsUnit T := by
      let _ := (Pi.basisFun ℤ (Fin (n + 1))).invertibleToMatrix bM'
      exact isUnit_of_invertible T
    have hTLeT : IsUnit Tᵀ := by
      rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
      exact hT
    refine ⟨hTLeT.unit, bN.repr ⟨v, hV5⟩ 0 * a 0, hsum.symm.trans ?_⟩
    congr 1
    funext j
    simp [IsUnit.unit_spec, T, bM', Module.Basis.toMatrix_apply]
  · omega

private lemma transpose_mulVec_first_basis {n : ℕ} (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Uᵀ *ᵥ (Fin.cons 1 0 : Fin (n + 1) → ℤ) = U 0 := by
  funext j
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

private lemma first_basis_ne_zero {n : ℕ} : (Fin.cons 1 0 : Fin (n + 1) → ℤ) ≠ 0 := fun h => by
  simpa using congrFun h 0

private lemma quadratic_form_int_smul {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (g : ℤ) (w : Fin k → ℤ) :
    quadraticForm B (castIntVec (g • w)) = (g : ℝ) ^ 2 * quadraticForm B (castIntVec w) := by
  have : castIntVec (g • w) = (g : ℝ) • castIntVec w := by
    funext i
    simp [castIntVec]
  rw [this, quadraticForm, mulVec_smul, smul_dotProduct, dotProduct_smul, quadraticForm]
  simp only [smul_eq_mul]
  ring

private lemma exists_unimodular_corner_le {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : IntegralMinAtLeast B μ) (v : Fin (n + 1) → ℤ) (hWitness : v ≠ 0) :
    ∃ U : GL (Fin (n + 1)) ℤ, (unimodularCongr U B).IsSymm ∧ (unimodularCongr U B).det = B.det ∧
      IntegralMinAtLeast (unimodularCongr U B) μ ∧ unimodularCongr U B 0 0 ≤ quadraticForm B (castIntVec v) := by
  obtain ⟨U, g, hg⟩ := exists_unimodular_first_row_multiple v hWitness
  obtain ⟨h1, h2, h3⟩ := unimodular_congr_preserves_min U hB hμ
  refine ⟨U, h1, h2, h3, ?_⟩
  have hU3 : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0 ≠ 0 := by
    intro h
    apply hWitness
    rw [hg, h, smul_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hWitness
    rw [hg, zero_smul]
  have hAbsBound : unimodularCongr U B 0 0 =
      quadraticForm B (castIntVec ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) 0)) := by
    rw [← eval_first_basis_vector (unimodularCongr U B), eval_unimodular_congr, transpose_mulVec_first_basis]
  have hpos := hμ _ hU3
  have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have h : (1 : ℝ) ≤ |(g : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    nlinarith [sq_abs (g : ℝ)]
  rw [hAbsBound, hg, quadratic_form_int_smul]
  nlinarith

private lemma finite_sublevel_set : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → IntegralMinAtLeast B μ → ∀ c : ℝ, {v : Fin k → ℤ | quadraticForm B (castIntVec v) ≤ c}.Finite
  | 0, _, _, _, _, _, _ => Set.toFinite _
  | n + 1, B, μ, hB, hμ0, hμ, c => by
    let S := {q : ℝ | ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ quadraticForm B (castIntVec v) = q}
    have hSNe : S.Nonempty := ⟨_, Fin.cons 1 0, first_basis_ne_zero, rfl⟩
    have hBdd3 : BddBelow S := ⟨μ, by rintro q ⟨v, hWitness, rfl⟩; exact hμ v hWitness⟩
    have hinf : μ ≤ sInf S := le_csInf hSNe (by rintro q ⟨v, hWitness, rfl⟩; exact hμ v hWitness)
    have hIntegralMin : IntegralMinAtLeast B (sInf S) := fun v hWitness => csInf_le hBdd3 ⟨v, hWitness, rfl⟩
    obtain ⟨q, ⟨v, hWitness, rfl⟩, hq⟩ :=
      exists_lt_of_csInf_lt hSNe (show sInf S < 4 / 3 * sInf S by linarith)
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_unimodular_corner_le hB (by linarith) hIntegralMin v hWitness
    have hm1 : sInf S ≤ unimodularCongr U B 0 0 := by
      have := h3 _ first_basis_ne_zero
      rwa [eval_first_basis_vector] at this
    have hm0 : 0 < unimodularCongr U B 0 0 := by linarith
    have hS := schur_complement_min_bound h1 hm0 h3
    have hY := finite_sublevel_set n _ _ (schur_complement_isSymm h1) (by linarith) hS c
    have hfin : {w : Fin (n + 1) → ℤ | quadraticForm (unimodularCongr U B) (castIntVec w) ≤ c}.Finite := by
      refine (hY.biUnion fun y _ => (Set.finite_Icc
        (-⌈|firstRowTail (unimodularCongr U B) ⬝ᵥ castIntVec y / unimodularCongr U B 0 0| + |c| / unimodularCongr U B 0 0 + 1⌉)
        ⌈|firstRowTail (unimodularCongr U B) ⬝ᵥ castIntVec y / unimodularCongr U B 0 0| + |c| / unimodularCongr U B 0 0 + 1⌉).image
          fun x : ℤ => (Fin.cons x y : Fin (n + 1) → ℤ)).subset ?_
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Fin.cons_self_tail w, cast_fin_cons, eval_quadratic_form_complete_square h1 hm0.ne'] at hw
      generalize ht : firstRowTail (unimodularCongr U B) ⬝ᵥ castIntVec (Fin.tail w) / unimodularCongr U B 0 0 = t at hw
      have hqPos2 : 0 ≤ quadraticForm (schurComplement (unimodularCongr U B)) (castIntVec (Fin.tail w)) := by
        by_cases h0 : Fin.tail w = 0
        · have : castIntVec (Fin.tail w) = 0 := by funext i; simp [castIntVec, h0]
          simp [this, quadraticForm]
        · linarith [hS _ h0]
      have hsq : 0 ≤ unimodularCongr U B 0 0 * ((w 0 : ℝ) + t) ^ 2 := by positivity
      refine Set.mem_biUnion (x := Fin.tail w) (by simp only [Set.mem_ofPred_eq]; linarith)
        ⟨w 0, ?_, Fin.cons_self_tail w⟩
      rw [ht]
      have hc : 0 ≤ |c| / unimodularCongr U B 0 0 := div_nonneg (abs_nonneg c) hm0.le
      have hx : ((w 0 : ℝ) + t) ^ 2 ≤ |c| / unimodularCongr U B 0 0 := by
        rw [le_div_iff₀ hm0]
        nlinarith [le_abs_self c]
      have hx2 : |(w 0 : ℝ) + t| ≤ |c| / unimodularCongr U B 0 0 + 1 := by
        rcases le_or_gt (|(w 0 : ℝ) + t|) 1 with h | h
        · linarith
        · nlinarith [sq_abs ((w 0 : ℝ) + t)]
      have hx3 : |(w 0 : ℝ)| ≤ |t| + |c| / unimodularCongr U B 0 0 + 1 := by
        have := abs_sub ((w 0 : ℝ) + t) t
        rw [add_sub_cancel_right] at this
        linarith
      have hxBound : ((|w 0| : ℤ) : ℝ) ≤ ((⌈|t| + |c| / unimodularCongr U B 0 0 + 1⌉ : ℤ) : ℝ) := by
        rw [Int.cast_abs]
        exact hx3.trans (Int.le_ceil _)
      exact abs_le.mp (by exact_mod_cast hxBound)
    refine (hfin.image fun w => (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ w).subset ?_
    intro v hWitness
    refine ⟨((U⁻¹ : GL (Fin (n + 1)) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ᵀ *ᵥ v, ?_,
      transpose_mulVec_inv_cancel U v⟩
    simp only [Set.mem_ofPred_eq, eval_unimodular_congr, transpose_mulVec_inv_cancel]
    exact hWitness

private lemma exists_nonzero_int_vector_of_positive_bound {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {μ : ℝ}
    (hB : B.IsSymm) (hμ0 : 0 < μ) (hμ : IntegralMinAtLeast B μ) :
    ∃ v : Fin (n + 1) → ℤ, v ≠ 0 ∧ IntegralMinAtLeast B (quadraticForm B (castIntVec v)) := by
  let e : Fin (n + 1) → ℤ := Fin.cons 1 0
  let s := {v : Fin (n + 1) → ℤ | v ≠ 0 ∧ quadraticForm B (castIntVec v) ≤ quadraticForm B (castIntVec e)}
  have hs : s.Finite := (finite_sublevel_set _ B μ hB hμ0 hμ (quadraticForm B (castIntVec e))).subset
    fun v hWitness => hWitness.2
  obtain ⟨v, hWitness, hIntegralMin⟩ := Set.exists_min_image s (fun v => quadraticForm B (castIntVec v)) hs
    ⟨e, first_basis_ne_zero, le_rfl⟩
  refine ⟨v, hWitness.1, fun w hw => ?_⟩
  by_cases h : quadraticForm B (castIntVec w) ≤ quadraticForm B (castIntVec e)
  · exact hIntegralMin w ⟨hw, h⟩
  · linarith [hWitness.2]

private lemma triangular_succ_eq (n : ℕ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [Nat.add_sub_cancel]
  rcases n with _ | p
  · rfl
  · rw [show (p + 1 + 1) * (p + 1) = (p + 1) * (p + 1 - 1) + 2 * (p + 1) by
      rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ two_pos]

private lemma exists_basis_product_bound_aux : ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm →
    0 < μ → IntegralMinAtLeast B μ → ∃ U : GL (Fin k) ℤ,
      ∏ l, quadraticForm B (castIntVec ((U : Matrix (Fin k) (Fin k) ℤ) l)) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * B.det
  | 0, B, _, _, _, _ => ⟨1, by simp⟩
  | n + 1, B, μ, hB, hμ0, hμ => by
    obtain ⟨v, hWitness, hvMin⟩ := exists_nonzero_int_vector_of_positive_bound hB hμ0 hμ
    have hvPos : 0 < quadraticForm B (castIntVec v) := lt_of_lt_of_le hμ0 (hμ v hWitness)
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_unimodular_corner_le hB hvPos hvMin v hWitness
    have hm : IntegralMinAtLeast (unimodularCongr U B) (unimodularCongr U B 0 0) := fun w hw => le_trans h4 (h3 w hw)
    have hm0 : 0 < unimodularCongr U B 0 0 := by
      have := h3 _ first_basis_ne_zero
      rw [eval_first_basis_vector] at this
      linarith
    have hS := schur_complement_min_bound h1 hm0 hm
    obtain ⟨V, hV⟩ := exists_basis_product_bound_aux n (schurComplement (unimodularCongr U B)) _ (schur_complement_isSymm h1)
      (by linarith) hS
    let x : Fin n → ℤ := fun l =>
      round (-(firstRowTail (unimodularCongr U B) ⬝ᵥ castIntVec ((V : Matrix (Fin n) (Fin n) ℤ) l) /
        unimodularCongr U B 0 0))
    let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons 1 0) fun l => Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))
    have hNondegV : IsUnit (V : Matrix (Fin n) (Fin n) ℤ).det := (isUnit_iff_isUnit_det _).mp V.isUnit
    have hVl : ∀ l, (V : Matrix (Fin n) (Fin n) ℤ) l ≠ 0 := fun l h => by
      rw [det_eq_zero_of_row_eq_zero l fun j => congrFun h j] at hNondegV
      exact not_isUnit_zero hNondegV
    have hDetW : W.det = (V : Matrix (Fin n) (Fin n) ℤ).det := by
      rw [det_succ_row_zero, Fin.sum_univ_succ]
      simp [W, submatrix]
      rfl
    have hW : IsUnit W := by
      rw [isUnit_iff_isUnit_det, hDetW]
      exact hNondegV
    refine ⟨hW.unit * U, ?_⟩
    have hAction4 : ∀ l, quadraticForm B (castIntVec (((hW.unit * U : GL (Fin (n + 1)) ℤ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) l)) = quadraticForm (unimodularCongr U B) (castIntVec (W l)) := by
      intro l
      rw [Units.val_mul, IsUnit.unit_spec, mul_row_eq_transpose_mulVec, eval_unimodular_congr]
    simp only [hAction4]
    rw [Fin.prod_univ_succ]
    have hWNeZero : W 0 = Fin.cons 1 0 := rfl
    have hWs : ∀ l, W l.succ = Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l) := fun l => rfl
    simp only [hWNeZero, hWs, eval_first_basis_vector]
    have hfac : ∀ l ∈ Finset.univ, quadraticForm (unimodularCongr U B)
        (castIntVec (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) ≤
        4 / 3 * quadraticForm (schurComplement (unimodularCongr U B))
          (castIntVec ((V : Matrix (Fin n) (Fin n) ℤ) l)) := by
      intro l _
      have hq := hS _ (hVl l)
      rw [cast_fin_cons, eval_quadratic_form_complete_square h1 hm0.ne']
      have hr := sq_round_neg_add_le_quarter
        (firstRowTail (unimodularCongr U B) ⬝ᵥ castIntVec ((V : Matrix (Fin n) (Fin n) ℤ) l) / unimodularCongr U B 0 0)
      nlinarith
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ quadraticForm (unimodularCongr U B)
        (castIntVec (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l))) := by
      intro l _
      refine hm0.le.trans (hm _ fun h => hVl l ?_)
      funext j
      simpa using congrFun h j.succ
    have hProdBound := Finset.prod_le_prod₀ hnn hfac
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hProdBound
    rw [triangular_succ_eq, pow_add, ← h2, det_eq_corner_mul_schur_det h1 hm0.ne']
    calc unimodularCongr U B 0 0 * ∏ l, quadraticForm (unimodularCongr U B)
          (castIntVec (Fin.cons (x l) ((V : Matrix (Fin n) (Fin n) ℤ) l)))
        ≤ unimodularCongr U B 0 0 * ((4 / 3) ^ n * ∏ l, quadraticForm (schurComplement (unimodularCongr U B))
          (castIntVec ((V : Matrix (Fin n) (Fin n) ℤ) l))) :=
          mul_le_mul_of_nonneg_left hProdBound hm0.le
      _ ≤ unimodularCongr U B 0 0 * ((4 / 3) ^ n * ((4 / 3 : ℝ) ^ (n * (n - 1) / 2) *
          (schurComplement (unimodularCongr U B)).det)) := by gcongr
      _ = (4 / 3 : ℝ) ^ (n * (n - 1) / 2) * (4 / 3) ^ n *
          (unimodularCongr U B 0 0 * (schurComplement (unimodularCongr U B)).det) := by ring

theorem reduced_basis_product_le_det : ReducedBasisProductBound := by
  intro k B μ hB hμ0 hμ
  have hIntegralMin : IntegralMinAtLeast B μ := fun v hWitness => by
    rw [← double_sum_eq_eval_quadratic_form]
    exact hμ v hWitness
  obtain ⟨U, hU⟩ := exists_basis_product_bound_aux k B μ hB hμ0 hIntegralMin
  refine ⟨U, ?_⟩
  simpa only [double_sum_eq_eval_quadratic_form] using hU

end ArithmeticResults
