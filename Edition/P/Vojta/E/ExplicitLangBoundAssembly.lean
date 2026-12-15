/- Reading edition
Combines coordinate and period height estimates using monotonicity of size bounds and
nonnegativity of the truncated counting function to derive an explicit bound.
-/

module
public import P.Vojta.E.EffectiveSpecializationHeightReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Lang2
open StatementData NumberField Height MvPolynomial Module

private theorem bounded_mono120 {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : Exceptional2 a t) (hab : a ≤ b) : Exceptional2 b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, bounded_mono120 hb hab, ht⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : QuotOfSize2 a w x) (hab : a ≤ b) : QuotOfSize2 b w x :=
  let ⟨u, v, hu, hWitness, hNonzero, he⟩ := h
  ⟨u, v, bounded_mono120 hu hab, bounded_mono120 hWitness hab, hNonzero, he⟩

private theorem pair_bounded_mono {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : PairBounded2 a P T) (hab : a ≤ b) : PairBounded2 b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => exceptional_mono (h.2.2.1 i) hab,
    fun j => bounded_mono120 (h.2.2.2 j) hab⟩

private theorem period_representation_sized_mono {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : importedCharts.PeriodRepresentation P m k f} {a b : ℕ} (h : PeriodRepresentationSized a 𝒞) (hab :
        a ≤ b) : PeriodRepresentationSized b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨bounded_mono120 (h.2.1 t).1 hab, bounded_mono120 (h.2.1 t).2 hab⟩,
    fun t i c => bounded_mono120 (h.2.2.1 t i c) hab,
    fun t c l i => quot_of_size_mono (h.2.2.2 t c l i) hab⟩

private theorem trunc_count_nonneg (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.truncCount2 y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem specialization_height_from_sections : SpecializationHeightFromSections := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (pair_bounded_mono hP hgg)
    (period_representation_sized_mono h𝒞 hgg) (fun i => bounded_mono120 (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.val_add_le h2 (hG.le_growth_iterate 2 g)
  rcases hH F y hy with hE | hSection
  · exact Or.inl (exceptional_mono hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | hMulBound18
  · exact Or.inl (exceptional_mono hE (hGG'.le (hG.growth_le_step h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.le_growth_iterate 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.val_prod_le_add (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.iterate_growth_le_tower le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.growth_le_step ?_
    rw [two_mul, add_assoc]; exact hG.val_add_le hb2 (hG.le_growth_iterate 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.val_add_le (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.val_prod_le_add h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := trunc_count_nonneg P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [growthValue, Nat.cast_zero, zero_add] at hMulBound18 ⊢
  push_cast at hMulBound18 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have hHeightBound25 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := hSection
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hgGrowth : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hRBound : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.truncCount2 y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left hMulBound18 hgGrowth, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg hgGrowth (by linarith : (0 : ℝ) ≤ D - 1)]

end ArithmeticCore.V.Vojta.Lang2
