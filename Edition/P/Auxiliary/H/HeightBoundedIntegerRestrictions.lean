/- Reading edition
Studies restrictions where a bounded positive integer multiple of one tensor integrally
restricts to another, proving monotonicity, transitivity with multiplied bounds, and
compatibility with products and tensor powers.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensors

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def HeightRestricts (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ IntRestricts ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem IntRestricts.smul_both (h : IntRestricts S T) (c : ℚ) : IntRestricts (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [localApply_smul, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem IntRestricts.intSmul_self [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : IntRestricts ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine IntRestricts.sub2 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem HeightRestricts.one_le_height (h : HeightRestricts H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem IntRestricts.toHeightRestricts2 (h : IntRestricts S T) (hH : 1 ≤ H) : HeightRestricts H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem RatRestricts.exists_height [Nonempty V] (h : RatRestricts S T) : ∃ H, HeightRestricts H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_scaled_integral
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem HeightRestricts.mono (h : HeightRestricts H S T) (hH : H ≤ H') : HeightRestricts H' S T :=
  let ⟨q, hq, hQBound25, h⟩ := h
  ⟨q, hq, hQBound25.trans hH, h⟩

protected theorem HeightRestricts.trans (h : HeightRestricts H S T) (h' : HeightRestricts H' T U) : HeightRestricts (H * H') S U := by
  obtain ⟨q, hq, hQBound25, h⟩ := h
  obtain ⟨q', hq', hPosQ, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hQBound25 hPosQ (by positivity) ((Nat.cast_nonneg q).trans hQBound25)
  · have := (h.smul_both q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem HeightRestricts.trans_intRestricts (h : HeightRestricts H S T) (h' : IntRestricts T U) : HeightRestricts H S U := by
  simpa using h.trans (h'.toHeightRestricts2 le_rfl)

theorem IntRestricts.intRestricts_trans (h : IntRestricts S T) (h' : HeightRestricts H T U) : HeightRestricts H S U := by
  simpa using (h.toHeightRestricts2 le_rfl).trans h'

protected theorem HeightRestricts.tensor2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : HeightRestricts H S T) (h' : HeightRestricts H' S' T') : HeightRestricts (H * H') (tensor2 S S') (tensor2 T T') := by
  obtain ⟨q, hq, hQBound25, h⟩ := h
  obtain ⟨q', hq', hPosQ, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hQBound25 hPosQ (by positivity) ((Nat.cast_nonneg q).trans hQBound25)
  · convert h.tensor2 h' using 1
    funext z
    simp only [tensor2, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem HeightRestricts.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, HeightRestricts (H i) (S i) (T i)) :
    HeightRestricts (∏ i, H i) (bigTensor S) (bigTensor T) := by
  choose q hq hQBound25 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => hQBound25 i
  · convert IntRestricts.bigTensor h using 1
    funext z
    simp [bigTensor, prod_mul_distrib]

protected theorem HeightRestricts.scale2 (h : HeightRestricts H S T) (n : ℕ) : HeightRestricts (H ^ n) (scale2 n S) (scale2 n T) := by
  simpa [tensorPow_eq_bigTensor] using HeightRestricts.bigTensor (ι := Fin n) (X := fun _ => X) (Y := fun _ =>
      Y) (H := fun _ => H) fun _ => h

theorem HeightRestricts.power_le_power [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : HeightRestricts (H ^ (n - m)) (scale2 m T) (scale2 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have hNatAbsTLeH : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 hTNeZero) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) hNatAbsTLeH k
  · have h1 : IntRestricts ((t : ℚ) ^ k • scale2 m T) (tensor2 (scale2 m T) (scale2 k T)) :=
      IntRestricts.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [tensor2, scale2, ht, mul_comm]
    have h2 := ((IntRestricts.intSmul_self (t.sign ^ k) _).trans h1).trans (tensorPow_add T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem localApply_tensor_diagonal [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    localApply B (tensor2 (diagonalIndicator (A := A) univ) T) x = ∑ a, localApply (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [localApply]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [tensor2, diagonalIndicator, this]
  · intro p
    simp [tensor2, diagonalIndicator]

theorem IntRestricts.of_tensor_diagonal [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : IntRestricts S (tensor2 (diagonalIndicator (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, IntRestricts (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => localApply (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, localApply_tensor_diagonal, Finset.sum_apply]

end AuxiliaryTheory
