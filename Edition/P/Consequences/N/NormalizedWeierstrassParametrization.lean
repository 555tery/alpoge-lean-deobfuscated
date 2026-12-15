/- Reading edition
Upgrades a uniformization matching only x-coordinates to one with exact y-coordinates from
℘′, by showing the sign choice is locally constant on a connected complement of a
countable set.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements

public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def shiftedWeierstrassX2 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def signedWeierstrassY (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * shiftedWeierstrassX2 W L z - W.a₃) / 2

private lemma weierstrass_point_on_curve (hL : IsCompatiblePeriodPair W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (shiftedWeierstrassX2 W L z) (signedWeierstrassY W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [signedWeierstrassY, shiftedWeierstrassX2, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma neg_y_signed_eq_neg_sign (s z : ℂ) :
    W.toAffine.negY (shiftedWeierstrassX2 W L z) (signedWeierstrassY W L s z) = signedWeierstrassY W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, signedWeierstrassY]
  ring

private lemma exists_sign_point_formula (hL : IsCompatiblePeriodPair W L) {φ : ℂ →+ W.toAffine.Point}
    (hKer : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (shiftedWeierstrassX2 W L z) (signedWeierstrassY W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((hKer z).1 hφ) hz
  · have hxz : x = shiftedWeierstrassX2 W L z := by simpa [hφ, Point.xRep, shiftedWeierstrassX2] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (weierstrass_point_on_curve    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [neg_y_signed_eq_neg_sign] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : IsCompatiblePeriodPair W L) {φ : ℂ →+ W.toAffine.Point}
  (hKer : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL hKer hx

private lemma shifted_x_ne_of_not_mem {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : shiftedWeierstrassX2 W L z ≠ shiftedWeierstrassX2 W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := exists_sign_point_formula hL hKer hx hz
  obtain ⟨t, -, h', ht⟩ := exists_sign_point_formula hL hKer hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((hKer _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((hKer _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma deriv_weierstrass_p_eq_zero_of_double_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, hSqrtLe4, h, hs⟩ := exists_sign_point_formula hL hKer hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (hKer _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, neg_y_signed_eq_neg_sign] at e
  have hy := e.2
  simp only [signedWeierstrassY] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * hSqrtLe4

private lemma deriv_ne_zero_of_not_two_torsion {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := exists_sign_point_formula hL hKer hx hz
  refine h2 ((hKer _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [neg_y_signed_eq_neg_sign]
  simp only [signedWeierstrassY, h0, mul_zero]

private lemma addition_formula_sign_product {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (shiftedWeierstrassX2 W L z) (signedWeierstrassY W L s z) h)
    (ht : φ w = .some (shiftedWeierstrassX2 W L w) (signedWeierstrassY W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have hNonzero := shifted_x_ne_of_not_mem hL hKer hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne hNonzero] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne hNonzero] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne hNonzero, addX] at e1 e2
  have hd : shiftedWeierstrassX2 W L z - shiftedWeierstrassX2 W L w ≠ 0 := sub_ne_zero.2 hNonzero
  generalize hl₁ : (signedWeierstrassY W L s z - signedWeierstrassY W L t w) / (shiftedWeierstrassX2 W L z -
      shiftedWeierstrassX2 W L w) = l₁
    at e1
  generalize hl₂ : (signedWeierstrassY W L s z - W.toAffine.negY (shiftedWeierstrassX2 W L w) (signedWeierstrassY W L t w)) /
    (shiftedWeierstrassX2 W L z - shiftedWeierstrassX2 W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [neg_y_signed_eq_neg_sign] at hl₂
  simp only [signedWeierstrassY, shiftedWeierstrassX2] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def exceptionalLatticeTranslates (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma bad_root_places_countable (w : ℂ) : (exceptionalLatticeTranslates L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma bad_root_places_compl_connected (w : ℂ) : IsConnected (exceptionalLatticeTranslates L w)ᶜ :=
  (bad_root_places_countable w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : IsCompatiblePeriodPair W L) {φ : ℂ →+ W.toAffine.Point}
  (hKer : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL hKer hx

private lemma sign_eq_on_connected_compl {w : ℂ} (hw : w ∉ L.lattice) (hWeightAux4 : w + w ∉ L.lattice) {a b haStep hbStep : ℂ}
    (ha : a ∈ (exceptionalLatticeTranslates L w)ᶜ) (hb : b ∈ (exceptionalLatticeTranslates L w)ᶜ) {h h'}
    (hsa : φ a = .some (shiftedWeierstrassX2 W L a) (signedWeierstrassY W L haStep a) h)
    (hsb : φ b = .some (shiftedWeierstrassX2 W L b) (signedWeierstrassY W L hbStep b) h') : haStep = hbStep := by
  obtain ⟨t, hSq, h₀, ht⟩ := exists_sign_point_formula hL hKer hx hw
  have hPowNonnegQ := deriv_ne_zero_of_not_two_torsion hL hKer hx hw hWeightAux4
  have hMem7 : ∀ {z}, z ∈ (exceptionalLatticeTranslates L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [exceptionalLatticeTranslates, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (exceptionalLatticeTranslates L w)ᶜ →
      φ z = .some (shiftedWeierstrassX2 W L z) (signedWeierstrassY W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨hLt, hz2, hz3, hzAux9⟩ := hMem7 hz
    have hQ := deriv_ne_zero_of_not_two_torsion hL hKer hx hLt hzAux9
    simp only [f, addition_formula_sign_product hL hKer hx hLt hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (exceptionalLatticeTranslates L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (hMem7 hz).1) fun z hz => deriv_ne_zero_of_not_two_torsion hL hKer hx (hMem7 hz).1 (hMem7 hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (hMem7 hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (hMem7 hz).2.1)
    · exact (hP.mono fun z hz => (hMem7 hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (exceptionalLatticeTranslates L w)ᶜ := by
    intro z hz
    obtain ⟨s, hSqrtLe4, h'', hs⟩ := exists_sign_point_formula hL hKer hx (hMem7 hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * hSqrtLe4 + L.derivWeierstrassP w ^ 2 * hSq
  have key : f a = f b := by
    rcases (bad_root_places_compl_connected w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => hPowNonnegQ with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb hsb] at key
  have hPos12 : t ≠ 0 := by rintro rfl; norm_num at hSq
  exact mul_right_cancel₀ hPos12 (mul_right_cancel₀ hPowNonnegQ key)

private lemma sign_eq_of_not_two_torsion {a b haStep hbStep : ℂ} (ha : a ∉ L.lattice) (haAux6 : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (shiftedWeierstrassX2 W L a) (signedWeierstrassY W L haStep a) h)
    (hsb : φ b = .some (shiftedWeierstrassX2 W L b) (signedWeierstrassY W L hbStep b) h') : haStep = hbStep := by
  obtain ⟨u, hu⟩ := (((bad_root_places_countable (L := L) a).union (bad_root_places_countable b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, exceptionalLatticeTranslates, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, hLocalAux3, hu2⟩, -, hUpperBound7, hValInv5, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (exceptionalLatticeTranslates L u)ᶜ := by
    intro c hc hcBound3 hm hp
    simp only [Set.mem_compl_iff, exceptionalLatticeTranslates, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, hcBound3⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact sign_eq_on_connected_compl hL hKer hx hu1 hu2 (hmem ha haAux6 hua hLocalAux3) (hmem hb hb2 hUpperBound7 hValInv5) hsa hsb

end Group

private lemma exists_normalized_parametrization (hL : IsCompatiblePeriodPair W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (hKer : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (hReLt : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (shiftedWeierstrassX2 W L z₀) (signedWeierstrassY W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, hKer, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := exists_sign_point_formula hL hKer hx hz
  have hy : signedWeierstrassY W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [signedWeierstrassY, shiftedWeierstrassX2, deriv_weierstrass_p_eq_zero_of_double_mem hL hKer hx hz hz2]
    · rw [sign_eq_of_not_two_torsion hL hKer hx hz hz2 hz₀ hReLt hs e₀]
      simp [signedWeierstrassY, shiftedWeierstrassX2]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem normalized_uniformization_holds : NormalizedUniformizationFromBasic := by
  intro hKeyLe W L hL
  obtain ⟨φ, hsurj, hKer, hx⟩ := hKeyLe W L hL
  obtain ⟨z₀, hz₀⟩ := (bad_root_places_compl_connected (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, exceptionalLatticeTranslates, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨hLt, -, -, hz2⟩ := hz₀
  obtain ⟨s, hSqrtLe4, h, hs⟩ := exists_sign_point_formula hL hKer hx hLt
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination hSqrtLe4) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact exists_normalized_parametrization hL hsurj hKer hx hLt hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine exists_normalized_parametrization hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) hLt hz2 ?_
    · simp [hz]
    · simp [hKer]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (shiftedWeierstrassX2 W L z₀) (signedWeierstrassY W L (-1) z₀) = signedWeierstrassY W L 1 z₀ := by
        rw [neg_y_signed_eq_neg_sign, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
