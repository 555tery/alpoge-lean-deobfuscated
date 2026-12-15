/- Reading edition
Encodes a homogeneous polynomial family as a single boundary, transfers logarithmic
pluriform regularity and derives the generated Lang–Vojta statement from the supplied
finiteness hypothesis.
-/

import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness
import P.Arithmetic.R.RatioFinitenessToOpenPoints

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ImportedLogarithmicSpecialAck ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness

namespace ArithmeticCore.Hyperbolic2.Log2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s d : ℕ}

def singleBoundaryData (Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (hg : ∀ l, (g l).IsHomogeneous d)
    (h : ∃ l, aeval Y.x (g l) ≠ 0) : WeightedEquationSystem Y :=
  ⟨1, s, fun _ => g, fun _ => d, 1, fun _ => 0, one_pos, fun _ => hg, fun _ => h⟩

theorem single_boundary_regular_of_isLogOn (Y : ImportedModel k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) (h : ∃ l, aeval Y.x (g l) ≠ 0) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm2 k K p m} (hω : IsLogOn2 g d Y.x O ω) : (singleBoundaryData Y g hg h).HasLocalRepresentation O ω := by
  obtain ⟨t, c, z, hc, hz, hsum⟩ := hω
  by_cases hoff : OffBoundary2 g d Y.x O
  · refine ⟨t, c, z, fun _ _ _ => none, fun a e i => (hz a e i).2 hoff, fun a => ?_, hsum⟩
    simpa [singleBoundaryData] using hc a
  · simp only [OffBoundary2, not_forall, not_exists, not_le] at hoff
    obtain ⟨b, -, hb, hlt⟩ := hoff
    obtain ⟨l₀, -⟩ := id h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (aeval Y.x (g l)))
      ⟨l₀, Finset.mem_univ _⟩
    refine ⟨t, c, z, fun _ _ _ => some (0 : Fin 1), fun a e i => Or.inr ⟨rfl, aeval Y.x (g l) / Y.x b ^ d,
      ⟨b, l, hb, rfl, fun l' => hl l' (Finset.mem_univ _)⟩, hlt l⟩, fun a => ?_, hsum⟩
    simpa [singleBoundaryData] using hc a

theorem lang_vojta_generated_of_finiteness (hFI : FiniteIntegralRatioImage) : importedLangVojtaGenerated := by
  intro k K _ _ _ _ Y n s d g hn hk hg h ⟨hSetup, m, ω, hind, hreg⟩
  obtain ⟨G, e, hG, hGSpec, hfin⟩ := finite_integral_open_points_of_forms hFI hk Y (singleBoundaryData Y g hg h) hn hSetup ω hind
    fun i O hO => single_boundary_regular_of_isLogOn Y g hg h O (hreg i O hO)
  refine ⟨G * X 0, e + 1, hG.mul (isHomogeneous_X _ _), by simpa [Y.x_zero] using hGSpec, fun F _ _ T hF => ?_⟩
  let φ : Projectivization F (Fin (Y.M + 1) → F) → Fin (Y.M + 1) → F := fun x j => (x.rep 0)⁻¹ * x.rep j
  have hNonvanishing : ∀ x : Projectivization F (Fin (Y.M + 1) → F), aeval x.rep (G * X 0) ≠ 0 →
      x.rep 0 ≠ 0 ∧ aeval x.rep G ≠ 0 := by
    intro x hx
    rw [map_mul, aeval_X] at hx
    exact ⟨right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F T hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, hxW3, hxCond⟩, rfl⟩
    obtain ⟨h0, hPairSpec⟩ := hNonvanishing x hxW3
    refine ⟨inv_mul_cancel₀ h0, is_point_of_mul_of_ne_zero Y hx (inv_ne_zero h0), ?_, fun O hO j b hb hy => Or.inl ?_⟩
    · change aeval (fun i => (x.rep 0)⁻¹ * x.rep i) G ≠ 0
      rw [EmptySystemReduction.aeval_mul_of_homogeneous10 hG]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hPairSpec
    · obtain ⟨l, hl⟩ := hxCond O hO b (right_ne_zero_of_mul hb) fun i => by
        have := hy i
        simp only [φ] at this
        rwa [mul_div_mul_left _ _ (inv_ne_zero h0)] at this
      refine ⟨l, ?_⟩
      change 1 ≤ O.valuation (aeval (fun i => (x.rep 0)⁻¹ * x.rep i) (g l) / ((x.rep 0)⁻¹ * x.rep b) ^ d)
      rwa [EmptySystemReduction.aeval_mul_of_homogeneous10 (hg l), mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h0))]
  · rintro x ⟨-, hxW3, -⟩ x' ⟨-, hPairMemY, -⟩ hxx'
    have h0 := (hNonvanishing x hxW3).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep 0 * (x'.rep 0)⁻¹, funext fun i => ?_⟩
    have hi := congrFun hxx' i
    simp only [φ] at hi
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← hi, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end ArithmeticCore.Hyperbolic2.Log2
