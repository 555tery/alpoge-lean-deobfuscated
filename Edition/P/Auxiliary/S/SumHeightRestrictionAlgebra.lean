/- Reading edition
Defines bounded-sum height restriction for rational tensors, establishes its closure under
transitivity, substitutions, and tensor products, and derives it from rational restriction
and nonzero targets.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionClosureProperties

@[expose] public section

open Finset

namespace AuxiliaryTheory.AsympRestriction

open ExponentialEstimates

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def SumHeightRestricts (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, HeightRestricts H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace SumHeightRestricts

theorem of_fintype_sum {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (hIndexJ : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, HeightRestricts H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : SumHeightRestricts J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), hIndexJ, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : SumHeightRestricts J H S T) (hIndexJ : J ≤ J') (hH : H ≤ H') : SumHeightRestricts J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans hIndexJ, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem intRestricts_trans (h : SumHeightRestricts J H S T) (h' : HeightRestricts H' T U) : SumHeightRestricts J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.one_le_height) h'.one_le_height)⟩⟩

theorem trans_intRestricts (h : SumHeightRestricts J H S T) (h' : IntRestricts T U) : SumHeightRestricts J H S U := by
  simpa using h.intRestricts_trans (h'.toHeightRestricts2 le_rfl)

theorem sub2 (h : SumHeightRestricts J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    SumHeightRestricts J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(IntRestricts.sub' g fun _ => rfl).intRestricts_trans (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, SumHeightRestricts (J i) (H i) (S i) (T i)) : SumHeightRestricts (∏ i, J i) (∏ i, H i) (bigTensor S) (bigTensor T) := by
  choose n R hn hS hR using h
  refine of_fintype_sum (fun t : ∀ i, Fin (n i) => bigTensor fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨HeightRestricts.bigTensor fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [bigTensor, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [bigTensor, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem scale2 (h : SumHeightRestricts J H S T) (n : ℕ) : SumHeightRestricts (J ^ n) (H ^ n) (scale2 n S) (scale2 n T) := by
  simpa [tensorPow_eq_bigTensor] using SumHeightRestricts.bigTensor (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem tensor2 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : SumHeightRestricts J H S T) (h' : SumHeightRestricts J' H' S' T') :
    SumHeightRestricts (J * J') (H * H') (tensor2 S S') (tensor2 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine of_fintype_sum (fun t : Fin n × Fin n' => tensor2 (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.tensor2 (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [tensor2, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [tensor2, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.one_le_height)

variable [Nonempty V]

theorem of_ratRestricts {A : Type} [Fintype A] [DecidableEq A] (h : RatRestricts S (tensor2 (diagonalIndicator (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ SumHeightRestricts (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.exists_height
  obtain ⟨R, hS, hR⟩ := h.of_tensor_diagonal
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, coeffAbsSum2 ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => coeffAbsSum_nonneg _
  have hOneLeH : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, coeffAbsSum2 ((q : ℚ)⁻¹ • R a), by linarith, of_fintype_sum (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => coeffAbsSum2 ((q : ℚ)⁻¹ • R a)) (fun _ _ => coeffAbsSum_nonneg _) (mem_univ a)
    linarith [abs_coeff_le_coeffAbsSum ((q : ℚ)⁻¹ • R a) x]

theorem of_ne_zero2 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ SumHeightRestricts (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine of_ratRestricts ((RatRestricts.scaleParameter S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : RatRestricts (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := RatRestricts.prod_coeff_dominated (fun _ _ => 1) hT
  exact RatRestricts.trans (RatRestricts.sub' (fun _ x => (x, ())) fun x => by simp [tensor2]) ((RatRestricts.refl2 _).tensor2 h1)

theorem of_ratRestricts_tensorPow (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (hIndexJ : (J : ℝ) ≤ Real.exp (η * m))
    (h : RatRestricts (scale2 m S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, SumHeightRestricts (K * Real.exp (η * n)) (H ^ n) (scale2 n S) (scale2 n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := of_ratRestricts h
  obtain ⟨H₀, hHeightCondition, h₀⟩ := of_ne_zero2 S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le hHeightCondition hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := exists_tensorPow_mul_add_split l m r S
  have hTensorPowComparison : IntRestricts (tensor2 (scale2 r T) (scale2 l (scale2 m T))) (scale2 (l * m + r) T) :=
    ((tensor_comm _ _).1.trans ((tensorPow_mul T l m).2.tensor2 (IntRestricts.refl2 _))).trans (tensorPow_add T _ _).2
  refine ((((h₀.scale2 r).tensor2 (h₁.scale2 l)).trans_intRestricts hTensorPowComparison).sub2 (fun v x =>
      (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg hIndexJ l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end SumHeightRestricts

end AuxiliaryTheory.AsympRestriction
