/- Reading edition
Combines monotonicity and nonnegativity estimates with an inequality absorbing a small
multiple of the unknown height to derive a Lang bound.
-/

module
public import P.Arithmetic.E.ExplicitJumpThresholdsForHeightBounds

public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

open StatementData NumberField Height Module ArithmeticCore.V.Vojta MvPolynomial

namespace LangHeightBoundReduction

theorem bounded_mono127 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, bounded_mono127 h hb, hz⟩

theorem quot_of_size_mono {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonzero, heq⟩ := hx
  exact ⟨a, b, bounded_mono127 h ha, bounded_mono127 h hb, hNonzero, heq⟩

theorem pairBounded_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono h (hP.2.2.1 b), fun j => bounded_mono127 h (hP.2.2.2 j)⟩

theorem period_representation_sized_mono2 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : ArithmeticCore.V.importedCharts.PeriodRepresentation P m k f} (h𝒞 : PeriodRepresentationSized g 𝒞) :
        PeriodRepresentationSized g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨bounded_mono127 h (h𝒞.2.1 t).1, bounded_mono127 h (h𝒞.2.1 t).2⟩,
    fun t i a => bounded_mono127 h (h𝒞.2.2.1 t i a), fun t a l i => quot_of_size_mono h (h𝒞.2.2.2 t a l i)⟩

theorem le_linear_of_coupled_bounds {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hSumBound17 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have hENonneg : 0 ≤ E := le_trans (by positivity) hE
  have hCNonneg : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg hENonneg ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem truncCount_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.truncCount2 y := by
  unfold Pair.truncCount2
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg28 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end LangHeightBoundReduction

open LangHeightBoundReduction in
theorem lang_bound_of_height_estimates : LangHeightBoundReduction := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have hMonoEq : c ≤ G c := hG.le_growth_iterate 1 c
  have hSign5 : G g ≤ G c := hG.1 (by omega)
  have hGOne : G g ≤ G^[1] c := hSign5
  have hDoubleBound4 : 2 * G c ≤ G^[2] c := hG.val_prod_le_add (i := 1) (by have := hG.add_two_le_growth c; simp; omega) le_rfl
  have hGrowthBound5 : G (2 * G c) ≤ G^[3] c := hG.growth_le_step hDoubleBound4
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (exceptional_mono (hL.le hGOne (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (pairBounded_mono (by omega) hP)
      (period_representation_sized_mono2 (by omega) h𝒞) (fun i => bounded_mono127 (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (exceptional_mono (hL.le hGrowthBound5 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.add_two_le_growth g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine le_linear_of_coupled_bounds hA (by have := truncCount_nonneg P y; have := log_abs_discr_nonneg28 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast hSign5
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.val_prod_le_add (i := 1) (by have := hG.add_two_le_growth g; simp; omega) le_rfl
    have hHalfBound : m ≤ G^[2] g := by have := hG.le_growth_iterate 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.val_prod_le_add h2 hHalfBound) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.val_add_le (hG.up (show 1 ≤ G^[3] c by
      have := hG.le_growth_iterate 3 c; have := hG.add_two_le_growth c; have := hG.iterate_growth_le_tower (i :=
          1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) hGrowthBound5
    have h5 : 2 * G g ≤ G^[5] c := hG.val_prod_le_add (hG.up (show 2 ≤ G^[1] c by have := hG.add_two_le_growth c; simp; omega)
      (by norm_num)) (hG.up hGOne (by norm_num))
    have h6 : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.val_prod_le_add h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast h6

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
