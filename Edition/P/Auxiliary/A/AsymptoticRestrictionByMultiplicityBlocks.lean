/- Reading edition
Combines bounded-height restrictions for groups of equal multiplicity profile to realize
tensor powers asymptotically inside a direct sum of diagonal-amplified pushed tensors.
-/

module

public import P.Auxiliary.T.TensorPowerExpansionByMultiplicity
import P.Auxiliary.A.AsymptoticRestrictionOfTensorSums

@[expose] public section

open Finset Filter

namespace AuxiliaryTheory.TensorValuationBounds

theorem eq_zero_of_asympRestricts_zero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : GrowthClass}
    {S : (∀ v, X v) → ℚ} (h : AsympRestricts O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.eq_zero_of_restricts_zero

theorem eventually_exp_growth_bounds (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : GrowthClass}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def EvalHeightRestricts (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    HeightRestricts H (fun x => localApply (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem asympRestricts_eval_of_bounded_split {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : AsympRestricts O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ parameter2 : β → (∀ v, Fin n → Y v) → ℚ, scale2 n T = ∑ b, parameter2 b ∧ ∀ b,
      (∀ y, |(parameter2 b y : ℝ)| ≤ H ^ n) ∧
      EvalHeightRestricts (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (parameter2 b) (scale2 n U)) :
    AsympRestricts O (fun x => B' (ev a₀ e x)) U := by
  refine AsympRestricts.of_double_exp_approx hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := eventually_exp_growth_bounds (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨beta, hβ, hBetaAux⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, hJBound, M, k, hMk, hApprox⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨parameter2, hT, hb⟩ := split n beta
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => signedLocalApply (M t.1) (parameter2 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => hMk (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul hJBound hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) hBetaAux)
  · refine (abs_localApply_le (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ hBetaAux)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have homogeneousEvaluation : scale2 n (fun x => B' (ev a₀ e x)) x = scale2 n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (signedLocalApply (M t.1) (parameter2 t.2) (ε x) : ℝ) =
        ∑ j, (signedLocalApply (M j) (scale2 n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, signedLocalApply, localApply_sum, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [homogeneousEvaluation, hsum]
    exact hApprox (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem evalHeightRestricts_sum_of_scaled {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, IntRestricts ((q : ℚ) • T u) U) (s : Z → P) :
    EvalHeightRestricts A A' H (∑ u, T u) (tensor2 (diagonalIndicator (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => localApply (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => localApply (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [localApply_sum, localApply_smul, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine IntRestricts.sum2 fun u => (intRestricts_eval_push a₀ e s _).trans (IntRestricts.push ?_ _)
  exact IntRestricts.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev embedInterval {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  sigmaTensor fun b => tensor2 (diagonalIndicator (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (glue2 S b))

omit [Nonempty P] in
theorem integral_profile_block_sum {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (embedInterval S N s) :=
  Integral.sigmaTensor fun _ => (integral_diagonal _).tensor2 ((Integral.bigTensor fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem evalHeightRestricts_profile_sum {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (hScalarCondition : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // multiplicityProfile u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    EvalHeightRestricts A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // multiplicityProfile u = b},
        term S u.1) (scale2 n (embedInterval S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => hScalarCondition _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // multiplicityProfile u = b} with hu | hu
  · rw [Fintype.sum_empty, localApply_zero]
    exact (intRestricts_zero _).toHeightRestricts2 (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (evalHeightRestricts_sum_of_scaled (U := scale2 n (glue2 S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).trans_intRestricts ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact intRestricts_scaled_term_glue_pow ht hn u
  · refine IntRestricts.trans ?_ ((tensorPow_tensor _ _ n).2.trans ((IntRestricts.le_sigma_component (fun b =>
      tensor2 (diagonalIndicator (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (glue2 S b))) b).scale2 n))
    refine IntRestricts.tensor2 ((diagonal_le_of_card_le univ (by simpa using hN)).trans (tensorPow_diagonal univ n).2) ?_
    exact IntRestricts.sub' (fun _ a i v => a v i) fun _ => rfl

theorem asympRestricts_pow_profile_block_sum {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) →
    ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : AsympRestricts O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // multiplicityProfile u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : AsympRestricts O (scale2 L B) (embedInterval S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have hScalarCondition : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, hOneLeH, hCardAbsPowLeH, hRLe4⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have homogeneousEvaluation : scale2 L B = fun x => scale2 L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z =>
      Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [scale2, push, ev]
  rw [homogeneousEvaluation]
  refine asympRestricts_eval_of_bounded_split (integral_profile_block_sum (fun j => (hS j).1) N s) (h.scale2 L) _ _ (β :=
      ι → Fin (L + 1)) hOneLeH
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // multiplicityProfile u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      evalHeightRestricts_profile_sum hn ht hScalarCondition s b (hN n hn b) ((hr' b).trans hRLe4)⟩⟩
  · rw [tensorPow_tensorPow_sum_eq_sum_terms, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // multiplicityProfile u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // multiplicityProfile u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => abs_term_le (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hCardAbsPowLeH n

end AuxiliaryTheory.TensorValuationBounds
