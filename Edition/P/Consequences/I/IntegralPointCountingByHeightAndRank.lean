/- Reading edition
Combines naive and canonical height estimates with a torsion bound and counting modulo
multiples of a finitely generated subgroup to bound the number of integral points.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

open WeierstrassCurve
open scoped DirectSum

private theorem log_coeff_height_pos (A B : ℤ) : 0 < shortCurveHeight A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem canonical_height_zero (hQ : CanonicalHeightQuadraticity) {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0) :
    canonicalHeight4 (0 : ShortCurvePoint A B) = 0 := by
  have h := hQ A B hd 0 2
  rw [smul_zero] at h
  norm_num at h
  linarith

private theorem canonical_height_eq_zero_of_torsion (hQ : CanonicalHeightQuadraticity) {A B : ℤ}
    (hd : shortDiscriminantFactor A B ≠ 0) {P : ShortCurvePoint A B} (hP : IsOfFinAddOrder P) :
    canonicalHeight4 P = 0 := by
  have hk := hP.addOrderOf_pos
  have h := hQ A B hd P (addOrderOf P)
  rw [natCast_zsmul, addOrderOf_nsmul_eq_zero, canonical_height_zero hQ hd] at h
  have hNonzero : ((addOrderOf P : ℤ) : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk.ne')
  exact (mul_eq_zero.mp h.symm).resolve_left hNonzero

private theorem canonical_height_nonneg_of_lower_bound (hQ : CanonicalHeightQuadraticity) {c : ℝ} (hc : 0 < c)
    (hL : ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → IsFourthSixthPrimitive A B →
      ∀ P : ShortCurvePoint A B, ¬ IsOfFinAddOrder P → c * shortCurveHeight A B ≤ canonicalHeight4 P)
    {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0) (hr : IsFourthSixthPrimitive A B) (P : ShortCurvePoint A B) :
    0 ≤ canonicalHeight4 P := by
  by_cases hP : IsOfFinAddOrder P
  · exact (canonical_height_eq_zero_of_torsion hQ hd hP).ge
  · exact (mul_pos hc (log_coeff_height_pos A B)).le.trans (hL A B hd hr P hP)

private theorem rat_eq_int_of_sq_eq_int {y : ℚ} {k : ℤ} (h : y ^ 2 = k) :
    ∃ m : ℤ, y = m := by
  refine ⟨y.num, ?_⟩
  have hden := congrArg Rat.den h
  rw [Rat.den_pow, Rat.den_intCast] at hden
  have h1 : y.den = 1 := by simpa using hden
  exact ((Rat.den_eq_one_iff y).mp h1).symm

private theorem short_cubic_eq_of_nonsingular {A B : ℤ} {x y : ℚ}
    (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [shortWeierstrassCurve] using h1

private theorem le_max_pow_two {t : ℝ} {k : ℕ} (hk : k ≠ 0) : t ≤ max (t ^ k) 2 := by
  rcases le_or_gt t 2 with h | h
  · exact h.trans (le_max_right _ _)
  · exact (le_self_pow₀ (by linarith) hk).trans (le_max_left _ _)

private theorem log_max_abs_le_coeff_height (A B : ℤ) :
    Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) ≤ shortCurveHeight A B := by
  unfold shortCurveHeight
  apply Real.log_le_log (by positivity)
  refine max_le (max_le ?_ ?_) (le_max_right _ _)
  · exact (le_max_pow_two (t := |(A : ℝ)|) three_ne_zero).trans
      (max_le_max (le_max_left _ _) le_rfl)
  · have h := le_max_pow_two (t := |(B : ℝ)|) two_ne_zero
    rw [sq_abs] at h
    exact h.trans (max_le_max (le_max_right _ _) le_rfl)

private theorem naive_height_le_of_integral_point (hH : IntegralEllipticPointBound) :
    ∃ K : ℝ, ∀ A B : ℤ, shortDiscriminantFactor A B ≠ 0 → ∀ P : ShortCurvePoint A B,
      hasIntegralX P → P.naiveHeight ≤ K * shortCurveHeight A B := by
  obtain ⟨c, hc⟩ := hH
  refine ⟨max c 0, fun A B hd P hP => ?_⟩
  cases P with
  | zero => exact (hP : False).elim
  | some x y h =>
    obtain ⟨n, rfl⟩ := hP
    have heq := short_cubic_eq_of_nonsingular h
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, y = k :=
      rat_eq_int_of_sq_eq_int (k := n ^ 3 + A * n + B) (by rw [heq]; push_cast; ring)
    have hk : k ^ 2 = n ^ 3 + A * n + B := by exact_mod_cast heq
    have hb := hc A B n k hd hk (max |(A : ℝ)| |(B : ℝ)|) (le_max_left _ _) (le_max_right _ _)
    have hLBound : 0 ≤ Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) :=
      Real.log_nonneg (le_trans one_le_two (le_max_right _ _))
    have hJRel := log_max_abs_le_coeff_height A B
    have hNaiveHeightBound : (Affine.Point.some (n : ℚ) (k : ℚ) h).naiveHeight =
        Real.log (max |(n : ℝ)| 1) := by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some,
        Rat.logHeight₁_eq_log_max]
      simp [Nat.cast_natAbs]
    rw [hNaiveHeightBound]
    calc Real.log (max |(n : ℝ)| 1) ≤ c * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) := hb
      _ ≤ max c 0 * Real.log (max (max |(A : ℝ)| |(B : ℝ)|) 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hLBound
      _ ≤ max c 0 * shortCurveHeight A B := mul_le_mul_of_nonneg_left hJRel (le_max_right _ _)

private theorem card_le_pow_rank_mul_torsion_sq {M : Type*} [AddCommGroup M] {τ : ℕ}
    (hτ : ∀ s : Finset M, (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ τ)
    (G : AddSubgroup M) (hG : G.FG) {m : ℕ} (hm : m ≠ 0) (s : Finset M)
    (hsG : ∀ P ∈ s, P ∈ G)
    (hs : ∀ P ∈ s, ∀ Q ∈ s, ∀ R ∈ G, P - Q = m • R → IsOfFinAddOrder (P - Q)) :
    s.card ≤ m ^ Module.finrank ℤ G * τ ^ 2 := by
  classical
  have : AddGroup.FG G := (AddGroup.fg_iff_addSubgroup_fg G).mpr hG
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := G)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (⨁ i : ι, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let : Fintype (⨁ i : ι, ZMod (p i ^ e i)) := Fintype.ofFinite _
  have : NeZero m := ⟨hm⟩
  have hn : n ≤ Module.finrank ℤ G := by
    have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
    let g : (Fin n →₀ ℤ) →+ G := f.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
    have hg : Function.Injective g.toIntLinearMap := fun a b hab =>
      (Prod.mk.inj (f.symm.injective hab)).1
    have := LinearMap.finrank_le_finrank_of_injective hg
    simpa [Module.finrank_finsupp_self] using this
  have hT : Fintype.card (⨁ i : ι, ZMod (p i ^ e i)) ≤ τ := by
    let g : (⨁ i : ι, ZMod (p i ^ e i)) →+ M :=
      G.subtype.comp (f.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
    have hg : Function.Injective g := fun a b hab =>
      (Prod.mk.inj (f.symm.injective (Subtype.ext hab))).2
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hg]
    refine hτ _ fun P hP => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hP
    exact g.isOfFinAddOrder (isOfFinAddOrder_of_finite t)
  let key : M → (Fin n → ZMod m) × (⨁ i : ι, ZMod (p i ^ e i)) := fun P =>
    if h : P ∈ G then (fun i => (((f ⟨P, h⟩).1 i : ℤ) : ZMod m), (f ⟨P, h⟩).2) else 0
  have hAux : ∀ P ∈ s, ∀ Q ∈ s, key P = key Q → IsOfFinAddOrder (P - Q) := by
    intro P hP Q hQ hPQ
    have hPG := hsG P hP
    have hInitial5 := hsG Q hQ
    simp only [key, hPG, hInitial5, ↓reduceDIte, Prod.mk.injEq] at hPQ
    obtain ⟨h1, h2⟩ := hPQ
    set x := f ⟨P, hPG⟩ - f ⟨Q, hInitial5⟩ with hx
    have hdvd : ∀ i, (m : ℤ) ∣ x.1 i := fun i => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hx, Prod.fst_sub, Finsupp.sub_apply,
        Int.cast_sub, congrFun h1 i, sub_self]
    let v : Fin n →₀ ℤ := x.1.mapRange (fun z => z / (m : ℤ)) (by simp)
    have hxv : x = m • ((v, 0) : (Fin n →₀ ℤ) × (⨁ i : ι, ZMod (p i ^ e i))) := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [v, Int.mul_ediv_cancel' (hdvd i)]
      · simp [hx, h2]
    refine hs P hP Q hQ (f.symm (v, 0)) (f.symm (v, 0)).2 ?_
    have h3 : (⟨P, hPG⟩ : G) - ⟨Q, hInitial5⟩ = m • f.symm (v, 0) := by
      apply f.injective
      rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply, ← hx, hxv]
    exact congrArg Subtype.val h3
  have hFiberSum : ∀ a ∈ s.image key, (s.filter fun P => key P = a).card ≤ τ := by
    intro a ha
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp ha
    rw [← Finset.card_image_of_injective _ (sub_left_injective (b := P₀))]
    refine hτ _ fun D hD => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hPs, hPBound4⟩ := Finset.mem_filter.mp hP
    exact hAux P hPs P₀ hP₀ hPBound4
  have hcard := Finset.card_le_mul_card_image s τ hFiberSum
  have hCompat : (s.image key).card ≤ m ^ n * τ := by
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hT
  calc s.card ≤ τ * (m ^ n * τ) := hcard.trans (Nat.mul_le_mul_left _ hCompat)
    _ ≤ τ * (m ^ Module.finrank ℤ G * τ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hn))
    _ = m ^ Module.finrank ℤ G * τ ^ 2 := by ring

theorem integral_point_count_of_height_bounds : IntegralPointRankReduction := by
  intro hHL hHeightLower hComparison13 hReductionInput6 hQ hPeriodAux
  obtain ⟨K, hK⟩ := naive_height_le_of_integral_point hHL
  obtain ⟨c, hc, hL⟩ := hHeightLower
  obtain ⟨C, hC⟩ := hComparison13
  obtain ⟨τ, hτ⟩ := hPeriodAux
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ 4 * (K + |C|) < (m : ℝ) ^ 2 * c := by
    refine ⟨⌈4 * (K + |C|) / c⌉₊ + 1, by omega, ?_⟩
    have h1 : 4 * (K + |C|) / c < ((⌈4 * (K + |C|) / c⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (4 * (K + |C|) / c)]
    have h2 : (1 : ℝ) ≤ ((⌈4 * (K + |C|) / c⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 _
    rw [div_lt_iff₀ hc] at h1
    have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ h2 two_ne_zero) hc.le
    linarith
  refine ⟨max m (τ ^ 2), fun A B hd hr G hG s hs => ?_⟩
  have hIndexJ := log_coeff_height_pos A B
  have hInd2 : ∀ P ∈ s, canonicalHeight4 P ≤ (K + |C|) * shortCurveHeight A B := by
    intro P hP
    have h1 := (abs_le.mp (hC A B hd P)).2
    have h2 := hK A B hd P (hs P hP).2
    have h3 : C * shortCurveHeight A B ≤ |C| * shortCurveHeight A B :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hIndexJ.le
    linarith
  have hTorsion2 :
      ∀ P ∈ s, ∀ Q ∈ s, ∀ R ∈ G, P - Q = m • R → IsOfFinAddOrder (P - Q) := by
    intro P hP Q hQs R _ hPQ
    by_contra hnt
    have hR : ¬ IsOfFinAddOrder R := fun h => hnt (hPQ ▸ h.nsmul)
    have hLow4 := hL A B hd hr R hR
    have hQuadraticForm := hQ A B hd R m
    rw [natCast_zsmul, ← hPQ] at hQuadraticForm
    push_cast at hQuadraticForm
    have growthLabelVertex := hReductionInput6 A B hd P Q
    have hnn := canonical_height_nonneg_of_lower_bound hQ hc hL hd hr (P + Q)
    have hP' := hInd2 P hP
    have hQ' := hInd2 Q hQs
    have h4 : (m : ℝ) ^ 2 * (c * shortCurveHeight A B) ≤ (m : ℝ) ^ 2 * canonicalHeight4 R :=
      mul_le_mul_of_nonneg_left hLow4 (by positivity)
    have h5 : 4 * (K + |C|) * shortCurveHeight A B < (m : ℝ) ^ 2 * c * shortCurveHeight A B :=
      mul_lt_mul_of_pos_right hm hIndexJ
    linarith
  calc s.card ≤ m ^ Module.finrank ℤ G * τ ^ 2 :=
        card_le_pow_rank_mul_torsion_sq (hτ A B hd) G hG (by omega) s (fun P hP => (hs P hP).1) hTorsion2
    _ ≤ max m (τ ^ 2) ^ Module.finrank ℤ G * max m (τ ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (le_max_right _ _)
    _ = max m (τ ^ 2) ^ (1 + Module.finrank ℤ G) := by ring

end ArithmeticResults
