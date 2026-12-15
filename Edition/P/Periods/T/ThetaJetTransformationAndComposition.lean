/- Reading edition
Derives transformation laws for first and second theta moments and combines them to
construct compatible changes of theta coordinates along sequences of forward steps.
-/

import P.Periods.Q.QuadraticThetaJetsAndFrameFactorization
import P.Periods.T.ThetaCorrespondencesAndReductionChains

namespace Reduction24

open ArithmeticCore.AbelianHeights2 Matrix

variable {g : ℕ}

noncomputable def symmetricCoord (Z : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g) : ℂ :=
  Z p.1.1 p.1.2 / if p.1.1 = p.1.2 then 2 else 1

noncomputable def symmetricSquare (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (SymmetricIndex g) (SymmetricIndex g) ℂ :=
  of fun q p => symmetricCoord (A * symmetricDirection p * Aᵀ) q

private theorem symmetricDirection_isSymm (p : SymmetricIndex g) : (symmetricDirection p).IsSymm := by
  simp [symmetricDirection, Matrix.IsSymm, add_comm]

private theorem symmetricCoord_symmetricDirection (p q : SymmetricIndex g) :
    symmetricCoord (symmetricDirection p) q = if p = q then 1 else 0 := by
  obtain ⟨⟨i, j⟩, h : i ≤ j⟩ := p
  obtain ⟨⟨k, l⟩, h' : k ≤ l⟩ := q
  simp only [symmetricCoord, symmetricDirection, Matrix.add_apply, single_apply, Subtype.mk.injEq,
    Prod.mk.injEq]
  split_ifs <;> first | omega | norm_num

private theorem sum_symmetricCoord_smul {Z : Matrix (Fin g) (Fin g) ℂ} (h : Z.IsSymm) :
    ∑ p, symmetricCoord Z p • symmetricDirection p = Z := by
  have key : ∀ q : SymmetricIndex g,
    (∑ p, symmetricCoord Z p • symmetricDirection p) q.1.1 q.1.2 = Z q.1.1 q.1.2 :=
    fun q => by
      have h0 : (if q.1.1 = q.1.2 then 2 else 1 : ℂ) ≠ 0 := by split_ifs <;> norm_num
      rw [← div_left_inj' h0, Matrix.sum_apply, Finset.sum_div]
      simp only [Matrix.smul_apply, smul_eq_mul, mul_div_assoc]
      change ∑ p, symmetricCoord Z p * symmetricCoord (symmetricDirection p) q = symmetricCoord Z
        q
      simp [symmetricCoord_symmetricDirection]
  ext i j
  rcases le_total i j with k | k
  · exact key ⟨(i, j), k⟩
  · rw [← h.apply i j, ← key ⟨(j, i), k⟩, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ =>
      congrArg (symmetricCoord Z p * ·) ((symmetricDirection_isSymm p).apply j i)

private theorem symmetricSquare_conj (A : Matrix (Fin g) (Fin g) ℂ) (p : SymmetricIndex g) :
    ∑ q, symmetricSquare A q p • symmetricDirection q = A * symmetricDirection p * Aᵀ :=
  sum_symmetricCoord_smul (by simp [Matrix.IsSymm, (symmetricDirection_isSymm p).eq, Matrix.mul_assoc])

private theorem symmetricSquare_mul (A B : Matrix (Fin g) (Fin g) ℂ) :
    symmetricSquare (A * B) = symmetricSquare A * symmetricSquare B := by
  ext q p
  have : A * B * symmetricDirection p * (A * B)ᵀ = A * (B * symmetricDirection p * Bᵀ) * Aᵀ := by
    simp [Matrix.mul_assoc]
  rw [symmetricSquare, of_apply, this, ← symmetricSquare_conj, Matrix.mul_sum, Matrix.sum_mul,
    symmetricCoord,
    Matrix.sum_apply, Finset.sum_div, mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl

private theorem symmetricSquare_diagonal (d : Fin g → ℂ) :
    symmetricSquare (diagonal d) = diagonal fun p => d p.1.1 * d p.1.2 := by
  ext q p
  have : symmetricSquare (diagonal d) q p = d q.1.1 * d q.1.2 * symmetricCoord
    (symmetricDirection p) q := by
    simp only [symmetricSquare, of_apply, symmetricCoord, diagonal_transpose, mul_diagonal,
      diagonal_mul]
    ring
  simp [this, symmetricCoord_symmetricDirection, diagonal_apply, eq_comm]

private theorem prod_symmetricIndex_eq_pow (d : Fin g → ℂ) :
    ∏ p : SymmetricIndex g, d p.1.1 * d p.1.2 = (∏ i, d i) ^ (g + 1) := by
  have h (f : Fin g × Fin g → ℂ) :
    ∏ p : SymmetricIndex g, f p.1 = ∏ i, ∏ j, if i ≤ j then f (i, j) else 1 := by
    rw [← Fintype.prod_prod_type' fun i j => if i ≤ j then f (i, j) else 1, ← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) f).symm
  rw [Finset.prod_mul_distrib, h fun p => d p.1, h fun p => d p.2,
    Finset.prod_comm (f := fun i j => ite (i ≤ j) (d j) 1), ← Finset.prod_mul_distrib,
      ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have k (j : Fin g) :
    ((if i ≤ j then d i else 1) * if j ≤ i then d i else 1) = d i * if i = j then d i else 1 := by
    split_ifs <;> first | omega | simp
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => k j, Finset.prod_mul_distrib]
  simp [pow_succ]

theorem det_symmetricSquare (A : Matrix (Fin g) (Fin g) ℂ) :
    (symmetricSquare A).det = A.det ^ (g + 1) := by
  have hd (d : Fin g → ℂ) : (symmetricSquare (diagonal d)).det = (diagonal d).det ^ (g + 1) := by
    rw [symmetricSquare_diagonal, det_diagonal, det_diagonal, prod_symmetricIndex_eq_pow]
  have hm (A B : Matrix (Fin g) (Fin g) ℂ) :
      (symmetricSquare (A * B)).det = (symmetricSquare A).det * (symmetricSquare B).det := by
    rw [symmetricSquare_mul, det_mul]
  refine diagonal_transvection_induction (fun A => (symmetricSquare A).det = A.det ^ (g + 1)) A
    (fun d _ => hd d)
    (fun t => ?_) fun A B hA hB => by rw [hm, hA, hB, det_mul, mul_pow]
  obtain ⟨i, j, h, c⟩ := t
  have e : diagonal (Function.update 1 i 2) * transvection i j c =
      transvection i j c * transvection i j c * diagonal (Function.update 1 i 2) := by
    rw [transvection_mul_transvection_same _ _ h]
    ext k l
    simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
      single_apply,
      Function.update_apply, Pi.one_apply]
    split_ifs <;> first | omega | ring
  have h₁ := hm (transvection i j c) (transvection i j (-c))
  rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero, ← diagonal_one,
    hd] at h₁
  have h₂ : (symmetricSquare (transvection i j c)).det ≠ 0 :=
    left_ne_zero_of_mul (h₁.symm.trans_ne (by simp))
  have h₃ : (symmetricSquare (diagonal (Function.update 1 i 2))).det ≠ 0 := by
    rw [hd, det_diagonal]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun k _ => by
      rw [Function.update_apply]; split_ifs <;> simp)
  have h₄ := congrArg (fun A => (symmetricSquare A).det) e
  simp only [hm] at h₄
  rw [mul_comm, mul_left_inj' h₃, left_eq_mul₀ h₂] at h₄
  rw [TransvectionStruct.toMatrix_mk, h₄, det_transvection_of_ne _ _ h, one_pow]

theorem card_symmetricIndex (g : ℕ) : Fintype.card (SymmetricIndex g) = g * (g + 1) / 2 := by
  have h := prod_symmetricIndex_eq_pow (g := g) fun _ => 2
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq, ← pow_mul] at h
  have h' : 2 * Fintype.card (SymmetricIndex g) = g * (g + 1) :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  omega

private theorem quadratic_symmetricDirection (u : Fin g → ℂ) (p : SymmetricIndex g) :
    u ⬝ᵥ symmetricDirection p *ᵥ u = 2 * (u p.1.1 * u p.1.2) := by
  simp only [symmetricDirection, add_mulVec, single_mulVec, dotProduct_add, one_mul]
  change u ⬝ᵥ Pi.single _ _ + u ⬝ᵥ Pi.single _ _ = _
  rw [dotProduct_single, dotProduct_single]
  ring

theorem exists_quadratic_monomial_transform (A : Matrix (Fin g) (Fin g) ℂ) :
    ∃ B : Matrix (SymmetricIndex g) (SymmetricIndex g) ℂ,
    B.det = A.det ^ (g + 1) ∧ ∀ (u : Fin g → ℂ) (p : SymmetricIndex g),
      (u ᵥ* A) p.1.1 * (u ᵥ* A) p.1.2 = ∑ q : SymmetricIndex g, u q.1.1 * u q.1.2 * B q p := by
  refine ⟨_, det_symmetricSquare A, fun u p => mul_left_cancel₀ two_ne_zero ?_⟩
  rw [← quadratic_symmetricDirection, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec,
    ← symmetricSquare_conj, sum_mulVec, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mulVec, dotProduct_smul, quadratic_symmetricDirection, smul_eq_mul]
  ring

end Reduction24

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : SymplecticAutomorphism ν} {κ : ℂ}
    {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem exp_pairing_mul_term_eq (h : Ω.IsSymm) (c a : RealCoordinatePair ν) (l : ν → ℤ) :
    expPiI (symplecticPairing3 c a) * term Ω (a + c) l =
    expPiI (complexifyVector a.1 ⬝ᵥ periodMap Ω a) *
      (expPiI (2 * (shiftedIndex3 c l ⬝ᵥ periodMap Ω a)) * term Ω c l) := by
  have e₁ : shiftedIndex3 (a + c) l = complexifyVector a.1 + shiftedIndex3 c l :=
    funext fun i => by simp [shiftedIndex3, complexifyVector]; ring
  have e₂ : ∀ b : RealCoordinatePair ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • shiftedIndex3 b l - complexifyVector b.1 := fun b =>
    funext fun i => by simp [shiftedIndex3, complexifyVector]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← exp_pi_i_add, symplecticPairing3, periodMap, ofReal_sub, ← dot_product_complexify,
    Prod.fst_add, Prod.snd_add, complexify_vector_add, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct,
      dot_product_mul_vec_comm_of_symm h (complexifyVector a.1) (shiftedIndex3 c l),
    dotProduct_comm (complexifyVector c.2)]
  congr 1
  ring

theorem hasDerivAt_weighted_theta_sum (h : (Ω.map im).PosDef) (c : RealCoordinatePair ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l,
      expPiI (s * (2 * (shiftedIndex3 c l ⬝ᵥ z))) * (shiftedIndex3 c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (shiftedIndex3 c l ⬝ᵥ z) * (shiftedIndex3 c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exists_term_exp_bound h c (Real.pi * (2 * ‖z‖) + 1)
  refine hasDerivAt_tsum_linear_twist one_pos ((summable_exp_neg_lattice_l1.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
    simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖shiftedIndex3 c l i‖ ≤ |c.1 i| + |(l i : ℝ)| :=
    (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖shiftedIndex3 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by
    positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_exp_pi_i, ← mul_add,
    ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem hasDerivAt_translated_first_jet (h : IsPeriodMatrix Ω) (c a : RealCoordinatePair ν) (j : ν) :
    HasDerivAt (fun t : ℝ => expPiI (symplecticPairing3 c (t • a)) * jets2 Ω (t • a + c) (some j))
      (a.1 j * theta7 Ω c + Real.pi * I * ∑' l,
        2 * (shiftedIndex3 c l ⬝ᵥ periodMap Ω a) * (shiftedIndex3 c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => expPiI (s * s * (complexifyVector a.1 ⬝ᵥ periodMap Ω a))) 0
    0 := by
    simpa [expPiI] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexifyVector a.1 ⬝ᵥ periodMap Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul
    (hasDerivAt_translate_theta_char2 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAt_weighted_theta_sum h.2 c (periodMap Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_norm_jet_terms h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_norm_jet_terms h.2 (t • a + c) none).of_norm.hasSum.mul_left
        ((t * a.1 j : ℝ) : ℂ))).mul_left
        (expPiI (symplecticPairing3 c (t • a)))
    rw [← jets_eq_tsum, ← jets_eq_tsum, jets_none_eq_theta_char h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, twisted_translate, ofReal_one, one_mul,
      mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := exp_pairing_mul_term_eq h.1 c (t • a) l
    simp only [period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, shiftedIndex3, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [expPiI, twisted_translate, symplecticPairing3]

theorem SymplecticAutomorphism.ThetaTransforms.first_jet_transform (h : T.ThetaTransforms Ω W κ) (hPeriod12 : IsPeriodMatrix Ω)
    (hW : IsPeriodMatrix W)
    (hA : ∀ a, periodMap W (T.map a) = A *ᵥ periodMap Ω a) (c : RealCoordinatePair ν) (j : ν) :
      jets2 Ω c (some j) =
      κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c)) * ∑ i,
        jets2 W (T.map c + scaledLatticePoint 2 T.unitCharacteristic) (some i) * A i j := by
  obtain ⟨P, hP⟩ := hPeriod12.exists_period_map_equiv
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := hasDerivAt_translate_theta_char2 hPeriod12 c a
  simp only [h.translate_theta_transform c, map_smul] at h1
  have h2 := h1.unique ((hasDerivAt_translate_theta_char2 hW (T.map c + scaledLatticePoint 2 T.unitCharacteristic)
    (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem SymplecticAutomorphism.ThetaTransforms.exists_second_moment_correction (h : T.ThetaTransforms Ω W κ) (hPeriod12 : IsPeriodMatrix Ω)
    (hW : IsPeriodMatrix W)
    (hA : ∀ a, periodMap W (T.map a) = A *ᵥ periodMap Ω a) (j k : ν) :
      ∃ δ, ∀ c d, d = T.map c + scaledLatticePoint 2 T.unitCharacteristic →
      ∑' l, shiftedIndex3 c l j * shiftedIndex3 c l k * term Ω c l = κ * expPiI
        (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c)) *
        (theta7 W d * δ + ∑' l, (shiftedIndex3 d l ᵥ* A) j * (shiftedIndex3 d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := hPeriod12.exists_period_map_equiv
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_translated_first_jet hW d (T.map a) i).mul_const (A i j)).const_mul
      (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c)))
  have h2 := (hasDerivAt_translated_first_jet hPeriod12 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.first_jet_transform hPeriod12 hW hA, hd, map_add, map_smul, ← T.sym_map c,
      symplectic_add_left, symplectic_add_right,
      ofReal_add, exp_pi_i_add, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (shiftedIndex3 d l ᵥ* A) k * (shiftedIndex3 d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ =>
      (((summable_norm_prod_mul_term hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (shiftedIndex3 d l ᵥ* A) j * (shiftedIndex3 d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (shiftedIndex3 d l ᵥ* A) k * (shiftedIndex3 d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, shiftedIndex3 c l j * shiftedIndex3 c l k * term Ω c l = ∑' l,
    shiftedIndex3 c l k * (shiftedIndex3 c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have h6 : ∑ i, (T.map a).1 i * (theta7 W d * A i j) = theta7 W d * ∑ i,
    (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left,
    add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, twisted_translate, ofReal_one, one_mul, ← hd,
      h6] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : SymplecticAutomorphism (Fin g)} {κ : ℂ}

theorem SymplecticAutomorphism.ThetaTransforms.exists_theta_jet_transform_matrix (h : T.ThetaTransforms Ω W κ) (hPeriod12 : IsPeriodMatrix Ω)
    (hW : IsPeriodMatrix W) :
    ∃ B : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ,
      B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      secondOrderJets Ω c = (κ * expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map c))) • secondOrderJets W
        (T.map c + scaledLatticePoint 2 T.unitCharacteristic) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := exists_quadratic_monomial_transform A
  choose δ hδ using h.exists_second_moment_correction hPeriod12 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none =>
    simp [vecMul, dotProduct, Fintype.sum_option, secondOrderJets_none_eq_theta hPeriod12.1, secondOrderJets_none_eq_theta hW.1, h.2.2 c,
      twisted_translate, mul_assoc]
  | some p =>
    rw [secondOrderJets_eq_tsum, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, secondOrderJets_none_eq_theta hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [secondOrderJets_eq_tsum, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_norm_prod_mul_term hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem SymplecticAutomorphism.exists_shifted_phase_change (T : SymplecticAutomorphism (Fin g)) : ∃ γ : ThetaTransformation3 (Fin g),
    (∀ a, γ.map a = T.map a + scaledLatticePoint 2 T.unitCharacteristic) ∧ ∀ a,
      γ.phase a = expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaledLatticePoint n l) = scaledLatticePoint n l' := fun n l =>
    (T.inverseMap l).imp fun l' e => by rw [scaledLatticePoint, scaledLatticePoint, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaledLatticePoint 2 T.unitCharacteristic)),
    fun a => expPiI (symplecticPairing3 (scaledLatticePoint 2 T.unitCharacteristic) (T.map a)), fun n a a' => ?_, ⟨T.unitCharacteristic, by
      simp⟩,
    fun a => norm_ex_ofReal _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [TorsionCongruent, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.forwardMap l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaledLatticePoint, scaledLatticePoint, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaledLatticePoint, scaledLatticePoint, symplectic_smul_left, symplectic_smul_right,
      symplectic_lattice_pair, expPiI, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.unitCharacteristic.1 ⬝ᵥ l'.2 - T.unitCharacteristic.2 ⬝ᵥ l'.1)]
    generalize T.unitCharacteristic.1 ⬝ᵥ l'.2 - T.unitCharacteristic.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem eq_of_characteristics_reduce_mod_one {b b' : BoundedCoordinatePair (Fin g) M}
    (h : TorsionCongruent 1 (boundedToRealPair b) (boundedToRealPair b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by
    simpa [boundedToRealPair, scaledLatticePoint, integerToRealPair] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by
      simpa [boundedToRealPair, scaledLatticePoint, integerToRealPair] using congrFun (congrArg Prod.snd hl) i))

theorem lattice_phase_pow_two_mul_level (hM : M ≠ 0) (b : BoundedCoordinatePair (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    expPiI ((l.1 ⬝ᵥ l.2 : ℤ) + symplecticPairing3 (boundedToRealPair b) (integerToRealPair l)) ^ (2 * M) =
      1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [torsion_point_eq_inv_smul_lattice, symplectic_smul_left,
    symplectic_lattice_pair]
  generalize (integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [expPiI, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem SymplecticAutomorphism.exists_affine_compatible_change (T : SymplecticAutomorphism (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : FiniteThetaTransformation g M, ∀ Ω W κ, IsPeriodMatrix Ω → IsPeriodMatrix W → T.ThetaTransforms Ω W κ →
      s.AffineCompatible Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_shifted_phase_change
  have h₁ (b : BoundedCoordinatePair (Fin g) M) :
    ∃ (b' : BoundedCoordinatePair (Fin g) M) (l : _),
    γ.map (boundedToRealPair b) = boundedToRealPair b' + integerToRealPair l := by
    obtain ⟨b', l, e⟩ :=
      (((γ.reducesIff M _ _).2 (torsion_reduces_to_zero_of_dvd hM dvd_rfl b)).trans
      (γ.map_zero.of_two_of_even h₂ hM)).exists_torsion_translate_mod_lattice hM
    exact ⟨b', l, by simpa [scaledLatticePoint, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : TorsionCongruent 1 (γ.map (boundedToRealPair b)) (boundedToRealPair (σ b)) :=
    ⟨l b, by simp [hσ, scaledLatticePoint]⟩
  have h₄ (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ≠ 0 := exp_pi_i_ne_zero _
  refine ⟨⟨σ, fun b => characteristicPhase4 b * γ.phase (boundedToRealPair b) * expPiI
    (((l b).1 ⬝ᵥ (l b).2 : ℤ) + symplecticPairing3 (boundedToRealPair (σ b)) (integerToRealPair (l b))) /
    characteristicPhase4 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ hPeriod12 hW h => ?_⟩
  · obtain ⟨b', e⟩ :=
      γ.exists_torsion_preimage_mod_lattice2 hM h₂ (torsion_reduces_to_zero_of_dvd hM dvd_rfl b)
    exact ⟨b', eq_of_characteristics_reduce_mod_one ((h₃ b').symm.trans e)⟩
  · have k (b : BoundedCoordinatePair (Fin g) M) : characteristicPhase4 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, characteristicPhase_pow_eq_one, one_pow]
    have k' : γ.phase (boundedToRealPair b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by
        ring, pow_mul, torsion_point_eq_inv_smul_lattice, ← scaledLatticePoint, γ.phasePow M _ h₂,
          one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, lattice_phase_pow_two_mul_level hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ :=
      hχ q ((γ.reducesIff 4 _ _).1 (hq.trans (γ.map_zero.of_two_of_even (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ((γ.reducesIff 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.exists_theta_jet_transform_matrix hPeriod12 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, FiniteThetaTransformation.null, thetaValue_eq_phase_mul_theta hPeriod12.1,
      thetaValue_eq_phase_mul_theta hW.1,
      h.2.2, twisted_translate, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← secondOrderJets_none_eq_theta hW.1,
        quadratic_jet_add_lattice_point, secondOrderJets_none_eq_theta hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => secondOrderJets Ω (boundedToRealPair (f i)) j) = of (fun i j =>
      (κ * (γ.phase (boundedToRealPair (f i)) *
        expPiI (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + symplecticPairing3 (boundedToRealPair (σ (f i)))
          (integerToRealPair (l (f i)))))) *
          ((of fun i j => secondOrderJets W (boundedToRealPair (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply,
        quadratic_jet_add_lattice_point,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, characteristicPhase4 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, FiniteThetaTransformation.thetaProduct2, frameValue_eq_prod_mul_det hPeriod12, frameValue_eq_prod_mul_det hW, secondOrderJetDeterminant, e,
      det_mul_column,
      det_mul, secondOrderJetDeterminant, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, card_symmetricIndex, Function.comp_apply, thetaFrameExponent]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem FiniteThetaTransformation.exists_identity_change :
    ∃ s : FiniteThetaTransformation g M, s.IsBijectiveOnPeriods ∧ ∀ Ω, s.null Ω = thetaConstant M Ω ∧
    s.thetaProduct2 Ω = fun f => thetaFrameDeterminant M Ω f ^ 4 := by
  let s : FiniteThetaTransformation g M :=
    ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = thetaConstant M Ω ∧ s.thetaProduct2 Ω = fun f => thetaFrameDeterminant M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [FiniteThetaTransformation.thetaProduct2, s]⟩
  have k (Ω) : s.AffineCompatible Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω hPeriod12 => ⟨Ω, hPeriod12, k Ω⟩, fun Ω hPeriod12 => ⟨Ω, hPeriod12, k Ω⟩⟩, h⟩

theorem FiniteThetaTransformation.exists_composite_change (r s : FiniteThetaTransformation g M) :
    ∃ u : FiniteThetaTransformation g M, ∀ Ω W Z, r.AffineCompatible Ω W → s.AffineCompatible W Z → u.AffineCompatible Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.phasePow, s.phasePow,
      one_mul], fun χ h => s.map_covers _ (r.map_covers χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, FiniteThetaTransformation.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, FiniteThetaTransformation.thetaProduct2, smul_eq_mul, Function.comp_apply, mul_pow,
      Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem ForwardStep.exists_surjective_theta_transform {W : Matrix (Fin g) (Fin g) ℂ} (s : ForwardStep Ω W) :
    ∃ (T : SymplecticAutomorphism (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, IsPeriodMatrix Z → IsPeriodMatrix (f Z) ∧ (∃ Y, IsPeriodMatrix Y ∧ f Y = Z) ∧ ∃ κ,
        T.ThetaTransforms Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_theta_transform_translation hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨siegel_add_symmetric_int k hS, exists_siegel_add_symmetric_int_eq k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_theta_transform_unimodular hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨siegel_unimodular_congruence k hU, exists_siegel_unimodular_congr_eq k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, partialInversion i, rfl, fun Z k =>
      ⟨isPeriodMatrix_partialInversionMatrix k i, exists_partial_inversion_preimage k i, _, partial_inversion_theta_compatible k i⟩⟩

theorem exists_affine_compatible_change (hM : M ≠ 0) (h₂ : Even M) (h : IsPeriodMatrix Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen ForwardStep Ω W) : ∃ s : FiniteThetaTransformation g M, s.IsBijectiveOnPeriods ∧ s.AffineCompatible Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := FiniteThetaTransformation.exists_identity_change (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_surjective_theta_transform
    obtain ⟨s, hs⟩ := T.exists_affine_compatible_change hM h₂
    have k (Z) (hDataZ : IsPeriodMatrix Z) : s.AffineCompatible Z (f Z) :=
      (hf Z hDataZ).2.2.elim fun κ => hs _ _ κ hDataZ (hf Z hDataZ).1
    obtain ⟨u, hu⟩ := r.exists_composite_change s
    refine ⟨u, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hu _ _ _ r₂ (k _ (siegel_of_forward_steps c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hDataZ).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end Reduction24

end
