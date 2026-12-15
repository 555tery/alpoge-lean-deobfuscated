/- Reading edition
Derives composition, inversion, rescaling, base change, and first-order congruence
formulas for Laurent series automorphisms from uniqueness of the uniformizer substitution.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma coeff_mul_zero_below_sum {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ij.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy ij.2 (by omega), mul_zero]

private lemma ideal_supported_add {I : Ideal R} {x y : R⸨X⸩} (hx : SupportedIn (I : Set R) x)
    (hy : SupportedIn (I : Set R) y) : SupportedIn (I : Set R) (x + y) := fun n => by
  rw [HahnSeries.coeff_add]; exact I.add_mem (hx n) (hy n)

private lemma ideal_supported_neg {I : Ideal R} {x : R⸨X⸩} (hx : SupportedIn (I : Set R) x) :
    SupportedIn (I : Set R) (-x) := fun n => by
  rw [HahnSeries.coeff_neg]; exact I.neg_mem (hx n)

private lemma ideal_supported_mul_left {I : Ideal R} (x : R⸨X⸩) {y : R⸨X⸩} (hy : SupportedIn (I : Set R) y) :
    SupportedIn (I : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact I.sum_mem fun ij _ => I.mul_mem_left _ (hy ij.2)

private lemma ideal_supported_mul_right {I : Ideal R} {x : R⸨X⸩} (y : R⸨X⸩) (hx : SupportedIn (I : Set R) x) :
    SupportedIn (I : Set R) (x * y) := by
  rw [mul_comm]; exact ideal_supported_mul_left y hx

private lemma mul_supported_in_ideal_sq {I : Ideal R} {x y : R⸨X⸩} (hx : SupportedIn (I : Set R) x)
    (hy : SupportedIn (I : Set R) y) : SupportedIn ((I ^ 2 : Ideal R) : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun ij _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx ij.1) (hy ij.2)

private lemma coeff_mem_of_single_coeff_mem {S : Type} [CommRing S] (F : R⸨X⸩ →+ S⸨X⸩)
    (A : AddSubgroup S)
    (hF : ∀ (N : ℤ) (y : R⸨X⸩), (∀ m < N, y.coeff m = 0) → ∀ m < N, (F y).coeff m = 0)
    (hs : ∀ k c n, (F (single k c)).coeff n ∈ A) (y : R⸨X⸩) (n : ℤ) : (F y).coeff n ∈ A := by
  obtain ⟨P, hP⟩ : ∃ P : R⸨X⸩, P = ∑ k ∈ Finset.Ico y.order (n + 1), single k (y.coeff k) :=
    ⟨_, rfl⟩
  have hz : ∀ m < n + 1, (y - P).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : m ∈ Finset.Ico y.order (n + 1)
    · rw [Finset.sum_eq_single_of_mem m h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show m ≠ b from fun e => h (e ▸ hb)]),
        sub_zero]
      rw [Finset.mem_Ico] at h
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have h1 : F y = F P + F (y - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, hF _ _ hz n (lt_add_one n), add_zero, hP, map_sum,
    HahnSeries.coeff_sum]
  exact A.sum_mem fun k _ => hs k _ n

private lemma single_induction2 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hInd2 : ∀ (k : ℤ) c, P (single k c) → P (single (k + 1) c))
    (hCompare2 : ∀ (k : ℤ) c, P (single k c) → P (single (k - 1) c)) (k : ℤ) (c : R) :
    P (single k c) := by
  induction k using Int.induction_on with
  | zero => exact h0 c
  | succ k ih => exact hInd2 _ _ ih
  | pred k ih => exact hCompare2 _ _ ih

private lemma single_zero_eq_algebra_map (c : R) : (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
  simp [HahnSeries.algebraMap_apply']

private lemma single_one_mul_single_neg_one :
    (single 1 1 : R⸨X⸩) * single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, mul_one]; rfl

private lemma derivative_single (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp [zsmul_eq_mul]
  · simp [h, show n + 1 ≠ k by omega]

private lemma supported_in_ideal_zero (I : Ideal R) : SupportedIn (I : Set R) (0 : R⸨X⸩) := fun n => by
  rw [HahnSeries.coeff_zero]; exact I.zero_mem

private lemma eq_of_mul_eq_one {w a b : R⸨X⸩} (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

private lemma single_succ_eq_mul (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma single_pred_eq_mul (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma single_of_mul_closed (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hX : P (single 1 1)) (hXCoordNondeg : P (single (-1) 1))
    (k : ℤ) (c : R) : P (single k c) :=
  single_induction2 P h0 (fun k c h => by rw [single_succ_eq_mul]; exact hmul _ _ h hX)
    (fun k c h => by rw [single_pred_eq_mul]; exact hmul _ _ h hXCoordNondeg) k c

private lemma leading_scaled_auto_refl : IsLeadingScaledAuto (1 : Rˣ) (AlgEquiv.refl : R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  fun n y hy => ⟨hy, by rw [one_zpow, Units.val_one, one_mul]; rfl⟩

private lemma leading_scaled_auto_symm {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) :
    IsLeadingScaledAuto μ⁻¹ Φ.symm := by
  intro n y hy
  have hyz : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
  have hLow4 : ∀ m < n, (Φ.symm y).coeff m = 0 := by
    intro m hm
    by_contra hFirstMoment
    have hZero : Φ.symm y ≠ 0 := fun h => hFirstMoment (by rw [h, HahnSeries.coeff_zero])
    have hValEq : (Φ.symm y).order < n :=
      lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hFirstMoment) hm
    have h := (hΦ (Φ.symm y).order (Φ.symm y) fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hyz, hy _ hValEq] at h
    exact hZero (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  refine ⟨hLow4, ?_⟩
  have h2 := (hΦ n (Φ.symm y) hLow4).2
  rw [hyz] at h2
  rw [h2, ← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

private lemma leading_scaled_auto_trans {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ)
    (hΨ : IsLeadingScaledAuto ν Ψ) : IsLeadingScaledAuto (μ * ν) (Φ.trans Ψ) := by
  intro n y hy
  obtain ⟨h1, h2⟩ := hΦ n y hy
  obtain ⟨h3, h4⟩ := hΨ n (Φ y) h1
  refine ⟨h3, ?_⟩
  rw [AlgEquiv.trans_apply, h4, h2, mul_zpow, Units.val_mul]
  ring

private def scaleLaurentCoeffs (μ : Rˣ) : R⸨X⸩ →+ R⸨X⸩ where
  toFun y := ⟨fun n => ((μ ^ n : Rˣ) : R) * y.coeff n,
    y.isPWO_support.mono fun n hn h => hn (by simp only [h, mul_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private lemma coeff_rescale4 (μ : Rˣ) (y : R⸨X⸩) (n : ℤ) :
    (scaleLaurentCoeffs μ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n := rfl

private lemma rescale_single (μ : Rˣ) (k : ℤ) (c : R) :
    scaleLaurentCoeffs μ (single k c) = single k (((μ ^ k : Rˣ) : R) * c) := by
  ext n
  rw [coeff_rescale4, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private lemma uniformizer_diff_zero_below_one {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) :
    ∀ m < (1 : ℤ), (Φ (single 1 1) - single 1 1).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, (hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne
    (by omega)).1 m hm, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma exists_rescaling_auto (hex : UniqueAutoFromUniformizer) (μ : Rˣ) : ∃ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩,
    IsLeadingScaledAuto μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n := by
  obtain ⟨Φ, ⟨hΦ, hX⟩, -⟩ := hex R μ (single 1 (μ : R)) (HahnSeries.coeff_single_same _ _)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega))
  refine ⟨Φ, hΦ, fun y n => ?_⟩
  have hXCoordNondeg : Φ (single (-1) 1) = single (-1) ((μ⁻¹ : Rˣ) : R) := by
    refine eq_of_mul_eq_one (w := single 1 (μ : R)) ?_ ?_
    · rw [← hX, ← map_mul, single_one_mul_single_neg_one, map_one]
    · rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have hs : ∀ (k : ℤ) (c : R), Φ (single k c) = scaleLaurentCoeffs μ (single k c) := by
    refine single_induction2 (fun y => Φ y = scaleLaurentCoeffs μ y) (fun c => ?_) (fun k c h => ?_)
      (fun k c h => ?_)
    · rw [rescale_single, single_zero_eq_algebra_map, Φ.commutes, zpow_zero, Units.val_one,
        one_mul, single_zero_eq_algebra_map]
    · simp only [rescale_single] at h ⊢
      rw [single_succ_eq_mul, map_mul, h, hX, HahnSeries.single_mul_single, zpow_add_one,
        Units.val_mul]
      congr 1; ring
    · simp only [rescale_single] at h ⊢
      rw [single_pred_eq_mul, map_mul, h, hXCoordNondeg, HahnSeries.single_mul_single, ← sub_eq_add_neg,
        zpow_sub_one, Units.val_mul]
      congr 1; ring
  have key := coeff_mem_of_single_coeff_mem ((Φ : R⸨X⸩ →+* R⸨X⸩).toAddMonoidHom - scaleLaurentCoeffs μ) ⊥
    (fun N z hz m hm => by
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_rescale4, (hΦ N z hz).1 m hm, hz m hm,
        mul_zero, sub_zero])
    (fun k c n => by
      rw [AddSubgroup.mem_bot]
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, coeff_rescale4]
      rw [hs, coeff_rescale4, sub_self]) y n
  rw [AddSubgroup.mem_bot] at key
  simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingHom.coe_coe, HahnSeries.coeff_sub, coeff_rescale4] at key
  exact sub_eq_zero.1 key

private lemma laurent_map_add {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x + y).map ρ = x.map ρ + y.map ρ := by
  ext; simp

private lemma laurent_map_mul {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

private lemma laurent_map_one {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (1 : R⸨X⸩).map ρ = 1 := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

private lemma map_single3 {R' : Type} [CommRing R'] (ρ : R →+* R') (k : ℤ) (c : R) :
    (single k c : R⸨X⸩).map ρ = single k (ρ c) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma leading_scaled_auto_base_change (hex : UniqueAutoFromUniformizer) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ)
    (R' : Type) [CommRing R'] (ρ : R →+* R') : ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩,
      IsLeadingScaledAuto (Units.map (ρ : R →* R') μ) Φ' ∧ ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  have hu := hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨Φ', ⟨hPhiAux, hX'⟩, -⟩ := hex R' (Units.map (ρ : R →* R') μ) ((Φ (single 1 1)).map ρ)
    (by rw [HahnSeries.map_coeff, hu.2, HahnSeries.coeff_single_same, mul_one, zpow_one]; rfl)
    (fun n hn => by rw [HahnSeries.map_coeff, hu.1 n hn, map_zero])
  refine ⟨Φ', hPhiAux, fun y => ?_⟩
  have hX : Φ' ((single 1 1 : R⸨X⸩).map ρ) = (Φ (single 1 1)).map ρ := by
    rw [map_single3, map_one, hX']
  have hXCoordNondeg : Φ' ((single (-1) 1 : R⸨X⸩).map ρ) = (Φ (single (-1) 1)).map ρ := by
    refine eq_of_mul_eq_one (w := (Φ (single 1 1)).map ρ) ?_ ?_
    · rw [← hX, ← map_mul, ← laurent_map_mul, single_one_mul_single_neg_one, laurent_map_one,
        map_one]
    · rw [← laurent_map_mul, ← map_mul, single_one_mul_single_neg_one, map_one, laurent_map_one]
  have hs : ∀ (k : ℤ) (c : R), Φ' ((single k c : R⸨X⸩).map ρ) = (Φ (single k c)).map ρ := by
    refine single_of_mul_closed (fun y => Φ' (y.map ρ) = (Φ y).map ρ) (fun c => ?_)
      (fun a b ha hb => ?_) hX hXCoordNondeg
    · rw [map_single3, single_zero_eq_algebra_map, single_zero_eq_algebra_map, Φ'.commutes, Φ.commutes,
        ← single_zero_eq_algebra_map, ← single_zero_eq_algebra_map, map_single3]
    · rw [laurent_map_mul, map_mul, ha, hb, map_mul, laurent_map_mul]
  let F : R⸨X⸩ →+ R'⸨X⸩ := AddMonoidHom.mk' (fun y => Φ' (y.map ρ) - (Φ y).map ρ) fun a b => by
    simp only [laurent_map_add, map_add]; abel
  have key := coeff_mem_of_single_coeff_mem F ⊥
    (fun N z hz m hm => by
      have h1 : ∀ m < N, (z.map ρ).coeff m = 0 := fun m hm => by
        rw [HahnSeries.map_coeff, hz m hm, map_zero]
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        (hPhiAux N _ h1).1 m hm, (hΦ N z hz).1 m hm, map_zero, sub_zero])
    (fun k c n => by simp only [F, AddMonoidHom.mk'_apply, hs, sub_self, HahnSeries.coeff_zero,
      AddSubgroup.zero_mem])
  ext n
  have := key y n
  rw [AddSubgroup.mem_bot] at this
  simpa only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, sub_eq_zero] using this

private lemma derivative_coeff_zero_below_sub_one {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by omega), smul_zero]

private lemma scaled_auto_first_order_congruence {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) (I : Ideal R)
    (he : SupportedIn (I : Set R) (Φ (single 1 1) - single 1 1)) (y : R⸨X⸩) :
    SupportedIn (I : Set R) (Φ y - y) ∧ SupportedIn ((I ^ 2 : Ideal R) : Set R)
      (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y) := by
  set X : R⸨X⸩ := single 1 1 with hLiftEq
  set prefixPartitionSum : R⸨X⸩ := single (-1) 1 with single_mul_eq
  set u := Φ X with huEq
  set v := Φ prefixPartitionSum with hvDef
  have hXMulPrefix : X * prefixPartitionSum = 1 := single_one_mul_single_neg_one
  have huv : u * v = 1 := by rw [huEq, hvDef, ← map_mul, hXMulPrefix, map_one]
  have hSubPrefixSupported : SupportedIn (I : Set R) (v - prefixPartitionSum) := by
    rw [show v - prefixPartitionSum = -(prefixPartitionSum * v) * (u - X) by linear_combination prefixPartitionSum * huv - v * hXMulPrefix]
    exact ideal_supported_mul_left _ he
  have hPrefixSubSupported : SupportedIn (I : Set R) (prefixPartitionSum - v) := by rw [← neg_sub]; exact ideal_supported_neg hSubPrefixSupported
  have hs : ∀ (k : ℤ) (c : R), SupportedIn (I : Set R) (Φ (single k c) - single k c) ∧
      SupportedIn ((I ^ 2 : Ideal R) : Set R) (Φ (single k c) - single k c -
        (u - X) * LaurentSeries.derivative R (single k c)) := by
    refine single_induction2 (fun y => SupportedIn (I : Set R) (Φ y - y) ∧
      SupportedIn ((I ^ 2 : Ideal R) : Set R) (Φ y - y - (u - X) * LaurentSeries.derivative R y))
      (fun c => ?_) (fun k c h => ?_) (fun k c h => ?_)
    · rw [derivative_single, Int.cast_zero, zero_mul, HahnSeries.single_eq_zero, mul_zero,
        single_zero_eq_algebra_map, Φ.commutes, sub_self, sub_zero]
      exact ⟨supported_in_ideal_zero _, supported_in_ideal_zero _⟩
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k + 1) c) =
          LaurentSeries.derivative R (single k c) * X + single k c := by
        rw [derivative_single, derivative_single, hLiftEq, HahnSeries.single_mul_single,
          add_sub_cancel_right, sub_add_cancel, mul_one, ← HahnSeries.single_add]
        congr 1; push_cast; ring
      have hm : Φ (single (k + 1) c) = Φ (single k c) * u := by rw [single_succ_eq_mul, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k + 1) c) - single (k + 1) c = (Φ (single k c) - single k c) * u +
          single k c * (u - X) by rw [hm, single_succ_eq_mul]; ring]
        exact ideal_supported_add (ideal_supported_mul_right u h1) (ideal_supported_mul_left _ he)
      · rw [show Φ (single (k + 1) c) - single (k + 1) c -
            (u - X) * LaurentSeries.derivative R (single (k + 1) c) =
          (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * X +
            (Φ (single k c) - single k c) * (u - X) by rw [hm, hd, single_succ_eq_mul]; ring]
        exact ideal_supported_add (ideal_supported_mul_right X h2) (mul_supported_in_ideal_sq h1 he)
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k - 1) c) =
          LaurentSeries.derivative R (single k c) * prefixPartitionSum - single k c * prefixPartitionSum * prefixPartitionSum := by
        rw [derivative_single, derivative_single, single_mul_eq, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          show k - 1 + -1 = k - 1 - 1 by ring, show k + -1 + -1 = k - 1 - 1 by ring,
          ← HahnSeries.single_sub]
        congr 1; push_cast; ring
      have hm : Φ (single (k - 1) c) = Φ (single k c) * v := by rw [single_pred_eq_mul, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k - 1) c) - single (k - 1) c = (Φ (single k c) - single k c) * v +
          single k c * (v - prefixPartitionSum) by rw [hm, single_pred_eq_mul]; ring]
        exact ideal_supported_add (ideal_supported_mul_right v h1) (ideal_supported_mul_left _ hSubPrefixSupported)
      · rw [show Φ (single (k - 1) c) - single (k - 1) c -
            (u - X) * LaurentSeries.derivative R (single (k - 1) c) =
          single k c * (prefixPartitionSum * ((u - X) * (prefixPartitionSum - v))) +
            (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * v +
            LaurentSeries.derivative R (single k c) * ((u - X) * (v - prefixPartitionSum)) by
          rw [hm, hd, single_pred_eq_mul]
          linear_combination (single k c * prefixPartitionSum) * huv - (single k c * v) * hXMulPrefix]
        exact ideal_supported_add (ideal_supported_add (ideal_supported_mul_left _ (ideal_supported_mul_left _ (mul_supported_in_ideal_sq he hPrefixSubSupported)))
          (ideal_supported_mul_right v h2)) (ideal_supported_mul_left _ (mul_supported_in_ideal_sq he hSubPrefixSupported))
  have heN := uniformizer_diff_zero_below_one hΦ
  let F₁ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => Φ y - y) fun a b => by
    simp only [map_add]; abel
  let F₂ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk'
    (fun y => Φ y - y - (u - X) * LaurentSeries.derivative R y) fun a b => by
      simp only [map_add]; ring
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_single_coeff_mem F₁ I.toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).1 n)) y n)
    simp only [F₁, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      sub_zero]
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeff_mem_of_single_coeff_mem F₂ (I ^ 2).toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).2 n)) y n)
    have h3 : ((u - X) * LaurentSeries.derivative R z).coeff m = 0 :=
      coeff_mul_zero_below_sum heN (derivative_coeff_zero_below_sub_one hz) m (by omega)
    simp only [F₂, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      h3, sub_zero]

theorem scaled_autos_of_uniformizer : ScaledAutosFromUniformizer := by
  intro hex R _
  exact ⟨leading_scaled_auto_refl, fun μ => ⟨exists_rescaling_auto hex μ, fun Φ hΦ => ⟨leading_scaled_auto_symm hΦ,
    fun _ _ hΨ => leading_scaled_auto_trans hΦ hΨ, fun R' _ ρ => leading_scaled_auto_base_change hex hΦ R' ρ,
    fun I he y => scaled_auto_first_order_congruence hΦ I he y⟩⟩⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
