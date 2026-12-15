/- Reading edition
Proves that a Gaussian rank bound and Vojta, chart or Lang-type bounds for a smaller
function transfer through a growth lift. The result yields the four height and counting
inequalities.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.B.BoundednessMonotonicity
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

namespace ExplicitBoundsAndTwoVarietyInputs

variable {G L G' : ℕ → ℕ}

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : Exceptional2 e t) :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono156 h hb, hz⟩

theorem le_apply3 (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.lowerTail g).le

theorem inner_bound_le_lift (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem inner_bound_add_le_lift (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.le_growth_iterate 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.growth_le_step (hG.1.val_add_le h₁ h₂))) (by norm_num)

theorem truncCount_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.truncCount2 y := by
  unfold Pair.truncCount2
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_abs_discr_nonneg42 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem mul_le_mul_of_le_size (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem linear_height_of_vojta (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : GaussianRankBound G) (hV : ImportedPairHeightWith L) :
    LinearErrorHeightBound G' := by
  intro g P T m k N f p q hfb hLogBound28 hp hq F _ _ y hy
  have hg := le_apply3 hG g
  rcases hV (G g) P T m k N f p q (forms_bounded_mono2 hg hfb) (hF g P T m k N f hfb.1 hLogBound28)
    (fun i => bounded_mono156 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptional_mono (inner_bound_le_lift hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := mul_le_mul_of_le_size k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast inner_bound_add_le_lift hG hL g _
    have hΛ := log_abs_discr_nonneg42 F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem shifted_height_of_chart (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : GaussianRankBound G) (hV : chartBoundsStatement L) :
    ShiftedErrorHeightBound G' := by
  intro g P T m k N f p q hfb hLogBound28 hp hq F _ _ y hy
  have hg := le_apply3 hG g
  rcases hV (G g) P T m k N f p q (forms_bounded_mono2 hg hfb) (hF g P T m k N f hfb.1 hLogBound28)
    (fun i => bounded_mono156 hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (exceptional_mono (inner_bound_add_le_lift hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := mul_le_mul_of_le_size k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast inner_bound_add_le_lift hG hL g _
    simp only at hI ⊢
    linarith

theorem linear_lang_of_imported (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : GaussianRankBound G) (hV : ImportedLangVojtaWith L) :
    LinearErrorLangBound G' := by
  intro g P T m f hfb hLogBound28 hind F _ _ y hy
  have hg := le_apply3 hG g
  rcases hV (G g) P T m f (forms_bounded_mono2 hg hfb) (hF g P T m 0 _ f hfb.1 hLogBound28) hind F y hy with hE | hI
  · exact Or.inl (exceptional_mono (inner_bound_le_lift hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast inner_bound_le_lift hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast inner_bound_add_le_lift hG hL g _
    have hΛ := log_abs_discr_nonneg42 F
    have ht := mul_le_mul_of_nonneg_right hA (truncCount_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem shifted_lang_of_imported (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : GaussianRankBound G) (hV : ImportedSharpLangVojtaWith L) :
    ShiftedErrorLangBound G' := by
  intro g P T m f hfb hLogBound28 hind F _ _ y hy
  have hg := le_apply3 hG g
  rcases hV (G g) P T m f (forms_bounded_mono2 hg hfb) (hF g P T m 0 _ f hfb.1 hLogBound28) hind F y hy with hE | hI
  · exact Or.inl (exceptional_mono (inner_bound_add_le_lift hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast inner_bound_le_lift hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast inner_bound_add_le_lift hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (log_abs_discr_nonneg42 F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (truncCount_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end ExplicitBoundsAndTwoVarietyInputs

theorem height_results_transfer : HeightResultsTransfer := fun _ _ _ hG hL hF =>
  ⟨ExplicitBoundsAndTwoVarietyInputs.linear_height_of_vojta hG hL hF, ExplicitBoundsAndTwoVarietyInputs.shifted_height_of_chart hG hL hF, ExplicitBoundsAndTwoVarietyInputs.linear_lang_of_imported hG hL hF,
    ExplicitBoundsAndTwoVarietyInputs.shifted_lang_of_imported hG hL hF⟩

end ArithmeticCore.EffectiveDerivationBounds
