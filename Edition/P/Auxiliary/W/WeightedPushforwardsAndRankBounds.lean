/- Reading edition
Establishes support and norm estimates for weighted pushforwards, bounds products and
finite sums, and proves decomposition rank bounds and evaluation invariance on flat frame
intervals.
-/

module

public import P.Auxiliary.T.TruncatedProductsAndSeparationRank

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def weightPushforward (w : Y → LaurentPoly) (r : Y → X) (x : X) : LaurentPoly := ∑ y, indicator2 (x = r y) * w y

lemma support_range_weight_pushforward {w : Y → LaurentPoly} (h : ∀ y, VarsInRange lo hi (w y)) (r : Y →
    X) (x : X) : VarsInRange lo hi (weightPushforward w r x) :=
  VarsInRange.sum2 fun y _ => (IsSign.indicator2 _).f670928.mul (h y)

variable [Fintype X]
lemma sum_weight_pushforward_mul (w : Y → LaurentPoly) (r : Y → X) (G : X → LaurentPoly) : ∑ x,
    weightPushforward w r x * G x = ∑ y, w y * G (r y) := by
  simp only [weightPushforward, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_indicator_eq_mul_right (r y) fun x => w y * G x

lemma sum_norm_weight_pushforward_le (w : Y → LaurentPoly) (r : Y → X) : ∑ x, norm2 D (weightPushforward w r x) ≤ ∑ y, norm2 D (w y) := by
  refine (sum_le_sum fun x _ => norm_sum_le2 _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [bool_indicator_of_false hx, zero_mul, norm_from_zero_zero],
      bool_indicator_of_true rfl, one_mul]
end

lemma sum_norm_mul_le_pow_add {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → LaurentPoly} {M : A → B → LaurentPoly}
    (hL : ∑ a, norm2 D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, norm2 D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, norm2 D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, norm2 D (L a * M a b) ≤ ∑ a, norm2 D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => norm_mul_le2).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (normOf_nonneg _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_norm_le_of_card_bound {A : Type} [Fintype A] {g m : ℕ} {f : A → LaurentPoly} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, norm2 D (f a) ≤ 2 ^ m) : ∑ a, norm2 D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma norm_mul_le_pow_add {a b : LaurentPoly} {c m : ℕ} (ha : norm2 D a ≤ 2 ^ c) (hb : norm2 D b ≤ 2 ^ m) :
    norm2 D (a * b) ≤ 2 ^ (c + m) :=
  norm_mul_le2.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (normOf_nonneg _ _) (by positivity))

lemma sum_prod_norm_le_pow_mul {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → LaurentPoly}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, norm2 D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, norm2 D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, norm2 D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_prod_pi]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => normOf_nonneg _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_rotate_three (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_extract_paired_coordinates (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace HasRankAtMost
variable {X Y Y' J : Type} {n : ℝ}
lemma nonneg2 {T : X → Y → LaurentPoly} (h : HasRankAtMost n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma sum_right_coordinate [Fintype Y'] {T : X → Y × Y' → LaurentPoly} (h : HasRankAtMost n T) :
    HasRankAtMost n fun x y => ∑ b, T x (y, b) :=
  (HasRankAtMost.sum2 (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma mul_right2 {T : X → Y → LaurentPoly} (h : HasRankAtMost n T) (f : Y → LaurentPoly) : HasRankAtMost n fun x y => T x y * f y :=
  (h.mul (HasRankAtMost.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → LaurentPoly) (B : Y → LaurentPoly) (j : Y → J) : HasRankAtMost (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => indicator2 (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_indicator_eq_mul_right (j y) fun m => A m x * B y).symm⟩
end HasRankAtMost

lemma matrix_rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.height_bounds {Frame2 : Frame} {i i' j h : ℕ} (hF : Frame2.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ Frame2.H (j - 1) ≤ h ∧ h ≤ Frame2.H j :=
  ⟨hF.1.trans e, (hF.sub2 e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma evaluation_eq_of_flat_interval {Frame2 : Frame} {i k h : ℕ} {w : LaurentPoly} (hF : Frame2.Flat i (i +
    k) h) (he : VarsInRange 0 i w) :
    frameEval Frame2.H (i + k) w = frameEval Frame2.H i w := by
  have all j (hj : j ≤ k) : frameEval Frame2.H (i + j) w = frameEval Frame2.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.height_bounds (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact truncEval_succ_eq h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end AuxiliaryTheory.SignedSumProduct
