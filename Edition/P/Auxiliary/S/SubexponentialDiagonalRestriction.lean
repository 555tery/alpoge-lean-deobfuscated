/- Reading edition
Combines universal tensor valuation inequalities with block repetition and remainder
bounds to obtain tensor power restrictions with arbitrarily small exponential rates of
diagonal overhead.
-/

module

public import P.Auxiliary.L.LogComplexityFunctionals
import Q.AdditionalResults.T.TensorRestrictionCountsAndPowerBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.TensorValuationExtension

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def RestrictsWithDiagonal (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  RatRestricts S (tensor2 (diagonalIndicator (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem diagonal_restricts_fin_of_card {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    RatRestricts (diagonalIndicator (A := A) (univ : Finset V)) (diagonalIndicator (A := Fin J) univ) :=
  RatRestricts.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [diagonalIndicator]

theorem RestrictsWithDiagonal.of_card_eq {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : RatRestricts S (tensor2 (diagonalIndicator (A :=
        A) univ) T)) : RestrictsWithDiagonal J S T :=
  h.trans ((diagonal_restricts_fin_of_card hA).tensor2 (RatRestricts.refl2 T))

theorem RestrictsWithDiagonal.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : RatRestricts S' S)
    (h : RestrictsWithDiagonal J S T) : RestrictsWithDiagonal J S' T := h'.trans h

theorem RestrictsWithDiagonal.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) →
    ℚ} (h : RestrictsWithDiagonal J S T)
    (h' : RatRestricts T T') : RestrictsWithDiagonal J S T' := h.trans ((RatRestricts.refl2 _).tensor2 h')

protected theorem RestrictsWithDiagonal.tensor2 {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : RestrictsWithDiagonal J S T) (h' : RestrictsWithDiagonal J' S' T') :
        RestrictsWithDiagonal (J * J') (tensor2 S S') (tensor2 T T') := by
  refine RestrictsWithDiagonal.of_card_eq (A := Fin J × Fin J') (by simp) ((RatRestricts.tensor2 h h').trans ?_)
  refine RatRestricts.trans (T := tensor2 (tensor2 (diagonalIndicator (A := Fin J) univ) (diagonalIndicator (A :=
      Fin J') univ)) (tensor2 T T')) ?_
    ((tensor_diagonal univ).1.upper_companion.tensor2 (RatRestricts.refl2 _))
  exact RatRestricts.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensor2]; ring

protected theorem RestrictsWithDiagonal.scale2 {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) →
    ℚ} (h : RestrictsWithDiagonal J S T) (n : ℕ) :
    RestrictsWithDiagonal (J ^ n) (scale2 n S) (scale2 n T) :=
  RestrictsWithDiagonal.of_card_eq (A := Fin n → Fin J) (by simp) <| (RatRestricts.scale2 h n).trans <|
      (tensorPow_tensor _ _ n).1.upper_companion.trans <|
    (tensorPow_diagonal univ n).1.upper_companion.tensor2 (RatRestricts.refl2 _)

theorem RestrictsWithDiagonal.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    RestrictsWithDiagonal (Fintype.card (∀ v, X v)) S T := by
  classical
  refine RestrictsWithDiagonal.of_card_eq (A := ∀ v, X v) rfl ((RatRestricts.scaleParameter S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : RatRestricts (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := RatRestricts.prod_coeff_dominated (fun _ _ => 1) hT
  refine RatRestricts.trans (T := tensor2 (diagonalIndicator (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((RatRestricts.refl2 _).tensor2 one)
  exact RatRestricts.sub' (fun _ a => (a, ())) fun x => by simp [tensor2]

theorem restricts_push_id (S : (∀ v, X v) → ℚ) : RatRestricts S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact RatRestricts.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_id_restricts (S : (∀ v, X v) → ℚ) : RatRestricts (push id S) S := RatRestricts.sub' (fun v z => z v) fun _ => rfl

theorem push_weight_le_of_val_le [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {φ :
        TensorRestrictions.FiniteTensor ℚ V → ℝ} (hφ : TensorRestrictions.SubFamily φ) :
    φ (TensorRestrictions.ofFunction (push id S)) ≤ φ (TensorRestrictions.ofFunction (push id T)) := by
  obtain ⟨F, hF⟩ := TensorValuation.exists_of_log_valuation hφ
  have hAtF := h F
  rw [hF, hF] at hAtF
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 (id : V → V))
  have hT := hφ.one_le_height _ t ht
  rcases (hφ.nonneg2 (TensorRestrictions.ofFunction (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 hAtF

theorem eventually_split_of_not_hardFineApprox [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ RestrictsWithDiagonal J (scale2 (m * k) S) (scale2 (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensorPow_ne_zero (push_ne_zero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, hIndexJ, R, hR, hsum⟩ := TensorRestrictions.dualValuation (TensorRestrictions.scale2 k (push id S))
      (TensorRestrictions.scale2 k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg2 _) (push_weight_le_of_val_le h0 h hφ) k
  refine ⟨m, J, hm, hIndexJ, ?_⟩
  have hTensorPowRelation : RestrictsWithDiagonal J (scale2 m (scale2 k (push id S))) (scale2 m (scale2 k (push id T))) := by
    have := RatRestricts.sum2 (S := R) (T := scale2 m (scale2 k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (hTensorPowRelation.left ((tensorPow_mul S m k).1.upper_companion.trans (((restricts_push_id S).scale2 k).scale2 m))).right
    ((((push_id_restricts T).scale2 k).scale2 m).trans (tensorPow_mul T m k).2.upper_companion)

theorem RestrictsWithDiagonal.flattenFinEquiv [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : RestrictsWithDiagonal J (scale2 N S) (scale2 N T)) (l r : ℕ) :
    RestrictsWithDiagonal (J ^ l * Fintype.card (∀ v, X v) ^ r) (scale2 (l * N + r) S) (scale2 (l * N + r) T) :=
  ((((h.scale2 l).left (tensorPow_mul S l N).1.upper_companion).right (tensorPow_mul T l N).2.upper_companion).tensor2
      ((RestrictsWithDiagonal.card S h0).scale2 r)).left
    (tensorPow_add S _ r).1.upper_companion |>.right (tensorPow_add T _ r).2.upper_companion

theorem pow_le_exp_mul {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hIndexJ : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left hIndexJ l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem eventually_restricts_exp_bound [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ RestrictsWithDiagonal J (scale2 n S) (scale2 n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have hKPos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, hIndexJ, hcov⟩ := eventually_split_of_not_hardFineApprox h0 h k
  set c := Fintype.card (∀ v, X v)
  have hEventuallyPowLeExp : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [hEventuallyPowLeExp] with n hn
  have hDivAddMod : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, hDivAddMod ▸ hcov.flattenFinEquiv h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := pow_le_exp_mul (l := n / (m * k)) hk hIndexJ (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 hKPos)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end AuxiliaryTheory.TensorValuationExtension
