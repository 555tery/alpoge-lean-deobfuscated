/- Reading edition
Derives uniform pair height, sharp discriminant pair height and log-form counting bounds
from the corresponding linear error, shifted error and Lang-type inequalities for a growth
function.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.P.PairHeightBoundSpecializations
public import P.Arithmetic.B.BoundedPresentationsOfLogForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
    ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

theorem uniform_pair_height_of_linear (G : ℕ → ℕ) (h : LinearErrorHeightBound G) :
    UniformModelPairHeightConjecture := by
  intro P m k N f hLogBound28 ε hε
  obtain ⟨g₁, T, hb₁, hApproxSpec7⟩ := log_form_bounded_presentation P m k N f hLogBound28
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    exists_bounded_presentation P T m k f ⌈1 / ε⌉₊ g₁ hb₁ hApproxSpec7
  obtain ⟨U, hU⟩ := specialization_bound_of_height_bound P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hLogBound28 hpb hp F y hy with hE | hBounded3
  · exact absurd hE hex
  · have hGEps : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hGEps
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

theorem sharp_discriminant_of_shifted (G : ℕ → ℕ) (h : ShiftedErrorHeightBound G) :
    SharpDiscriminantPairHeightBound := by
  intro P m k N f hLogBound28 d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := log_form_bounded_presentation P m k N f hLogBound28
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    exists_bounded_presentation P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := specialization_bound_of_height_bound P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have hGEps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y hDiff hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg hLogBound28 hp hqp F y hy with hex' | hle
  · rw [hDiff] at hex'
    exact absurd hex' hex
  · rw [hDiff] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem log_form_counting_of_lang (G : ℕ → ℕ) (h : LinearErrorLangBound G) :
    LogFormHeightCountingBound := by
  intro P m f _ hLogBound28 hind
  obtain ⟨g, T, hb, -⟩ := log_form_bounded_presentation P m 0 (P.n + 1) f hLogBound28
  obtain ⟨U, _, hU⟩ := exists_model_avoiding_exceptional P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hLogBound28 hind F _ (specialises_of_model_hom P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end ArithmeticCore.EffectiveDerivationBounds
