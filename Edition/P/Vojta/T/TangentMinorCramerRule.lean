/- Reading edition
Expresses tangent vectors through Cramer cofactors of the Jacobian matrix and relates
tangent log minors to bounded polynomial determinants, giving size control for the tangent
bound statement.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5 coeff_l1_norm_sum_le coeff_l1_norm_prod_le coeff_l1_norm_monomial coeff_l1_norm_one
  small_poly_closure)

private theorem small_mono15 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : Small2 2 a P)
    (hab : a ≤ b) : Small2 2 b P :=
  (small_poly_closure τ 2 a b P P le_rfl).1 hP hab

private theorem small_neg {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : Small2 2 b P) :
    Small2 2 b (-P) :=
  (small_poly_closure τ 2 b b P P le_rfl).2.1 hP

private theorem small_zero_one {τ : Type} (b : ℕ) :
    Small2 2 b (0 : MvPolynomial τ ℤ) ∧ Small2 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [coeffNatAbsSum5]⟩, ⟨by simp, by rw [coeff_l1_norm_one]; exact Nat.one_le_two_pow⟩⟩

private theorem small_det {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, Small2 2 b (M i j)) :
    Small2 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have hPointwise (π : Equiv.Perm n) :
      Small2 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : Small2 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (coeff_l1_norm_prod_le _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using small_neg hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (hPointwise π).1.trans (Nat.le_add_right _ _)),
    (coeff_l1_norm_sum_le _ _).trans ?_⟩
  calc ∑ π, coeffNatAbsSum5 (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (hPointwise π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem tangent_size_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem aeval_det2 {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def jacobianMatrix4 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def cramerTangent (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (jacobianMatrix4 ρ).det else 0
  | .inr j => ((jacobianMatrix4 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem det_mul_tangent_eq_aeval {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (hWitness : IsTangentData ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (jacobianMatrix4 ρ).det * v s l = aeval x (cramerTangent ρ s l) := by
  obtain ⟨-, -, hVanish, hsum⟩ := hWitness
  cases l with
  | inl t => simp only [cramerTangent, hVanish]; split_ifs <;> simp
  | inr j =>
    set J := (jacobianMatrix4 ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, hVanish, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, jacobianMatrix4,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have hMapEq12 : ((jacobianMatrix4 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [cramerTangent, aeval_det2, aeval_det2, hMapEq12, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem diag_det_mul_minor_eq {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (hWitness : IsTangentData ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (jacobianMatrix4 ρ).det * X (I t)).det * tangentLogMinor x v I =
      aeval x (Matrix.of fun s t => cramerTangent ρ s (I t)).det := by
  rw [aeval_det2, aeval_det2, tangentLogMinor, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← det_mul_tangent_eq_aeval hWitness]
  field_simp [hx t]

theorem tangent_minor_bounds_of_lift : TangentBoundsOfLift := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ hWitness
  have hsize := tangent_size_le_lift hG g
  rw [Fintype.card_sum] at hcard
  have hDerivative (l : σ ⊕ ν) (i : ν) : Small2 2 (2 * g) (pderiv l (ρ i)) :=
    (small_poly_closure _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have hDetAux4 (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, Small2 2 (2 * g) (M i j)) :
      Small2 2 (3 * g * g) M.det :=
    small_mono15 (small_det M hM) (by nlinarith)
  have hD : Small2 2 (3 * g * g) (jacobianMatrix4 ρ).det := hDetAux4 _ fun i j => hDerivative _ _
  have hnum (s : σ) (l : σ ⊕ ν) : Small2 2 (3 * g * g) (cramerTangent ρ s l) := by
    cases l with
    | inl t => simp only [cramerTangent]; split_ifs; exacts [hD, (small_zero_one _).1]
    | inr j =>
      refine hDetAux4 _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [small_neg (hDerivative _ i), hDerivative _ _]
  have hD0 : aeval x (jacobianMatrix4 ρ).det ≠ 0 := by
    rw [aeval_det2]
    convert hWitness.2.1 using 2
    ext i j
    simp [jacobianMatrix4]
  have hPowLe (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : Small2 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : Bounded2 (G' g) P :=
    small_mono15 hP (hb.trans hsize)
  have hIter6 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((det_mul_tangent_eq_aeval hv' s l).trans (det_mul_tangent_eq_aeval hWitness s l).symm)
  · exact ⟨_, _, hPowLe _ _ (hnum s l) hIter6, hPowLe _ _ hD hIter6, hD0, det_mul_tangent_eq_aeval hWitness s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, hPowLe _ _ (small_det _ fun s t => small_mono15 (hnum s (I t)) (Nat.le_succ _)) ?_,
      hPowLe _ _ (small_det (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      diag_det_mul_minor_eq hWitness I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (small_poly_closure _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, coeff_l1_norm_monomial]; simp⟩
      · exact small_mono15 (small_zero_one _).1 (Nat.zero_le _)
    · nlinarith
    · rw [aeval_det2, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (small_zero_one _).1, (small_zero_one _).2, by simp, ?_⟩
    rw [tangentLogMinor, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end ArithmeticCore.V.Vojta
