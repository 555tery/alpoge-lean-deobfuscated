/- Reading edition
Shows that the cyclic shift on d-tuples twisted by τ satisfies a power identity and has
Tate cohomology groups isomorphic to those of τ, using fixed-point and norm-kernel
comparisons.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private theorem mul_apply_end {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem sub_apply_end {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl

private theorem sum_apply_end {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

private theorem twisted_shift_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    cyclicShiftEnd τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl

private theorem shift_pow_apply_of_lt {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((cyclicShiftEnd τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, mul_apply_end, ih _ i (by omega), twisted_shift_apply,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))

private theorem pow_apply_of_fixed3 {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, mul_apply_end, hf, ih]

private theorem shift_pow_dim_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((cyclicShiftEnd τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (cyclicShiftEnd τ d) ^ d = cyclicShiftEnd τ d ^ (d - 1 - i.val) * cyclicShiftEnd τ d * cyclicShiftEnd τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [mul_apply_end, mul_apply_end, shift_pow_apply_of_lt τ d _ _ i (by omega), twisted_shift_apply,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    shift_pow_apply_of_lt τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))

private theorem shift_fixed_const_and_fixed {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : cyclicShiftEnd τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := pow_apply_of_fixed3 (cyclicShiftEnd τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := shift_pow_apply_of_lt τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := shift_pow_dim_apply τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm

private theorem shift_pow_dim_pow_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((cyclicShiftEnd τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, mul_apply_end, mul_apply_end, ih, shift_pow_dim_apply]

private theorem shift_pow_mul_eq_one {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : cyclicShiftEnd τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, shift_pow_dim_pow_apply, hτ]
  rfl

private theorem normSumEnd_mul_factor {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, normSumEnd σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [normSumEnd]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold normSumEnd
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]

private theorem normSumEnd_fixed {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (normSumEnd σ n f) = normSumEnd σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * normSumEnd σ n) f = 0 := by
    rw [normSumEnd, h1]
    rfl
  rw [mul_apply_end, sub_apply_end, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2

private theorem normSumEnd_shift_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    normSumEnd (cyclicShiftEnd τ d) (d * e) f = fun _ => normSumEnd τ e (∑ j, f j) := by
  have hfix := (shift_fixed_const_and_fixed τ d hd _ (normSumEnd_fixed _ _ (shift_pow_mul_eq_one τ d e hτ) f)).1
  funext i
  rw [hfix i, normSumEnd_mul_factor]
  simp only [normSumEnd, mul_apply_end, sum_apply_end, Finset.sum_apply, shift_pow_dim_pow_apply]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_pow_apply_of_lt τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))

private theorem mem_ker_iff_apply_zero {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker

private theorem mem_range_iff_exists {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range

private theorem mem_ker_one_sub_iff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [mem_ker_iff_apply_zero, sub_apply_end, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]

private theorem const_mem_normSum_range_iff {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (normSumEnd (cyclicShiftEnd τ d) (d * e)).range ↔ b ∈ (normSumEnd τ e).range := by
  rw [mem_range_iff_exists, mem_range_iff_exists]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((normSumEnd_shift_apply τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [normSumEnd_shift_apply τ d e hd hτ]
    funext i
    simp [hc]

private noncomputable def shiftFixedEquiv {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - cyclicShiftEnd τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (mem_ker_one_sub_iff τ _).2
    (shift_fixed_const_and_fixed τ d hd f.1 ((mem_ker_one_sub_iff _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (mem_ker_one_sub_iff _ _).2 (by
    funext i
    rw [twisted_shift_apply]
    split_ifs
    · rfl
    · exact (mem_ker_one_sub_iff τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((shift_fixed_const_and_fixed τ d hd f.1 ((mem_ker_one_sub_iff _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl

private theorem sum_twisted_shift {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, cyclicShiftEnd τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, cyclicShiftEnd τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [twisted_shift_apply, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : cyclicShiftEnd τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [twisted_shift_apply, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel

private theorem sum_one_sub_shift {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - cyclicShiftEnd τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [sub_apply_end, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    sum_twisted_shift]
  abel

private theorem hTelescope {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - cyclicShiftEnd τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [sub_apply_end, AddMonoid.End.one_apply, Pi.sub_apply, twisted_shift_apply]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have hFmEq : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← hFmEq, neg_eq_iff_add_eq_zero]
    exact hsum

private theorem mem_one_sub_shift_range_iff {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - cyclicShiftEnd τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [mem_range_iff_exists, mem_range_iff_exists]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sum_one_sub_shift τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - cyclicShiftEnd τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sum_one_sub_shift, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := hTelescope τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]

private def sumNormKernelHom {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (normSumEnd (cyclicShiftEnd τ (m + 1)) ((m + 1) * e)).ker →+ (normSumEnd τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((normSumEnd_shift_apply τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])

theorem shift_cohomology_equiv {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (cyclicShiftEnd τ d) ^ (d * e) = 1 ∧ Nonempty (FixedPointsModNorm (cyclicShiftEnd τ d) (d * e) ≃+ FixedPointsModNorm τ e) ∧
      Nonempty (oddTateCohomology (cyclicShiftEnd τ d) (d * e) ≃+ oddTateCohomology τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨shift_pow_mul_eq_one τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((normSumEnd (cyclicShiftEnd τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - cyclicShiftEnd τ (m + 1)).ker)
      ((normSumEnd τ e).range.addSubgroupOf (1 - τ).ker) (shiftFixedEquiv τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact const_mem_normSum_range_iff τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (normSumEnd τ e).ker)).comp
      (sumNormKernelHom τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (normSumEnd (cyclicShiftEnd τ (m + 1)) ((m + 1) * e)).ker := by
        rw [mem_ker_iff_apply_zero, normSumEnd_shift_apply τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have hRangeSubgroupEqKer : (1 - cyclicShiftEnd τ (m + 1)).range.addSubgroupOf
        (normSumEnd (cyclicShiftEnd τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact mem_one_sub_shift_range_iff τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq hRangeSubgroupEqKer).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

end CyclicCohomology

end RayNormReciprocity

end Deduction2
