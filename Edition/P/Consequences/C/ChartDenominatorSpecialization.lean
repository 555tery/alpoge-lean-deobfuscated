/- Reading edition
Derives a factorial denominator identity and expresses chart generators polynomially using
one inverse to transport the identity under specialization.
-/

module
public import P.Consequences.G.GroupLawChartInverseGeneration
public import P.Consequences.C.CountingBoundedIntegerPolynomials
public import P.Consequences.V.ValuativeBoundsForProjectiveChartRatios

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace GroupLawGeneratorBounds
variable {G : ℕ → ℕ}

theorem exists_chart_denominator_identity (hBox11 : Size2.BoxEstimates G) {E : IndependentParameterField} {g : ℕ} {ι : Type} [Fintype ι] {z : Option ι → E.K}
    (hz : E.StructuralData g z) (hy : ∀ l, AlgOfSize2 (G g) E.y (E.y l)) (hτ : Fintype.card E.τ ≤ G g)
    (hρ : AlgOfSize2 g E.y (z none)⁻¹) (hu0 : z none ≠ 0) (hmem : (z none)⁻¹ ∈ Algebra.adjoin ℚ (Set.range z)) :
    ∃ P : MvPolynomial (Option ι) ℤ, (((2 ^ G (G g)).factorial : ℕ) : E.K) = z none * aeval z P := by
  classical
  set u := z none
  let c : Empty → E.K := fun e => e.elim
  have hc : E.StructuralData g c := ⟨hz.1, by simp, fun e => e.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤ (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K) (x := ⟨u⁻¹, hle hmem⟩)
  obtain ⟨W, hMon, -, hValid3, hW⟩ := hBox11.integral2 E g Empty (Option ι) c z u⁻¹ hc hz hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hClosed4 : ∀ k a, ∃ n : ℤ, (((2 ^ G (G g)).factorial : ℕ) : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have hMem7 : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact ValuativeChartBound.exists_int_eq_factorial_mul_rat hBox11 hτ hy hMem7 ((hValid3 k).2 a)
  choose coeffWitness hPBound4 using fun k => ValuativeChartBound.exists_int_poly_of_scaled_coeffs (W.coeff k) ((2 ^ G (G g)).factorial) (hClosed4 k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, coeffWitness k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkLe18 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkLe18]
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from hMon.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, hPBound4]
  have hPointwise : ∀ k ∈ Finset.range m, u * ((((2 ^ G (G g)).factorial : ℕ) : E.K) * aeval z (W.coeff k) *
      z none ^ (m - 1 - k)) = (((2 ^ G (G g)).factorial : ℕ) : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have hkLe18 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [hkLe18, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl hPointwise, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

variable (S : ProductCompatibility) (θ : S.k) (D : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)) (b b' : Fin (S.r + 1))
  (d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)

def chartDenominator2 : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
  X (.inl b) * X (.inr b') * MvPolynomial.map (algebraMap S.k S.E) d₀

def chartRatioPolynomial2 : ChartRatioIndex S D → MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) S.E
  | none => rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inl _) => C (algebraMap S.k S.E θ)
  | some (.inr (.inl l)) => X (some l)
  | some (.inr (.inr (.inl true))) => X none * X (some (.inr b')) * rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inr (.inr (.inl false))) => X none * X (some (.inl b)) * rename some (MvPolynomial.map (algebraMap S.k S.E) d₀)
  | some (.inr (.inr (.inr d))) =>
    X none * X (some (.inl b)) * X (some (.inr b')) * rename some (MvPolynomial.map (algebraMap S.k S.E) d.1)

variable {F : Type} [Field F] [Algebra S.k F] [Algebra S.E F] [IsScalarTower S.k S.E F]

theorem aeval_chart_denominator (x y : Fin (S.r + 1) → F) :
    aeval (Sum.elim x y) (chartDenominator2 S b b' d₀) = x b * y b' * aeval (Sum.elim x y) d₀ := by
  simp [chartDenominator2, aeval_map_algebraMap]

theorem aeval_eq_cone_generators (x y : Fin (S.r + 1) → F) (h : x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0)
    (i : ChartRatioIndex S D) : aeval (fun o => o.elim (aeval (Sum.elim x y) (chartDenominator2 S b b' d₀))⁻¹ (Sum.elim x y))
      (chartRatioPolynomial2 S θ D b b' d₀ i) = chartRatioValues S θ D x y b b' (aeval (Sum.elim x y) d₀) i := by
  rw [aeval_chart_denominator]
  have hx : x b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hy : y b' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have ha : aeval (Sum.elim x y) d₀ ≠ 0 := right_ne_zero_of_mul h
  have hc : ∀ (c : F) (d : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
      aeval (fun o => Option.elim o c (Sum.elim x y)) (rename some (MvPolynomial.map (algebraMap S.k S.E) d)) =
        aeval (Sum.elim x y) d := fun c d => by
    rw [aeval_rename, aeval_map_algebraMap]
    rfl
  rcases i with _ | _ | l | (_ | _) | d
  · simp [chartRatioPolynomial2, chartRatioValues, aeval_rename, aeval_map_algebraMap, Function.comp_def]
  · simp [chartRatioPolynomial2, chartRatioValues, ← IsScalarTower.algebraMap_apply]
  · simp [chartRatioPolynomial2, chartRatioValues]
  · simp only [chartRatioPolynomial2, chartRatioValues, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inl]
    field_simp
  · simp only [chartRatioPolynomial2, chartRatioValues, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inr]
    field_simp
  · simp only [chartRatioPolynomial2, chartRatioValues, map_mul, aeval_X, hc, Option.elim_some, Option.elim_none, Sum.elim_inl,
      Sum.elim_inr]
    field_simp

theorem specialize_chart_denominator_identity {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {X₀ Y₀ : Fin (S.r + 1) → K} {x y : Fin (S.r + 1) → S.E} (h : SpecializesPolynomialRelations S.E (Sum.elim X₀ Y₀) (Sum.elim x y))
    (hw : x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0) (R : ℕ) (P : MvPolynomial (ChartRatioIndex S D) ℤ)
    (hR : (R : K) = aeval (Sum.elim X₀ Y₀) d₀ * aeval (chartRatioValues S θ D X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) P) :
    (R : S.E) = aeval (Sum.elim x y) d₀ * aeval (chartRatioValues S θ D x y b b' (aeval (Sum.elim x y) d₀)) P := by
  have hw' : aeval (Sum.elim x y) (chartDenominator2 S b b' d₀) ≠ 0 := by rw [aeval_chart_denominator]; exact hw
  have hW : X₀ b * Y₀ b' * aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := by
    rw [← aeval_chart_denominator]
    exact fun h0 => hw' (h _ h0)
  have h' := h.adjoin_inverse (chartDenominator2 S b b' d₀) hw'
  set Q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) S.E := C (R : S.E) -
    chartRatioPolynomial2 S θ D b b' d₀ none * bind₁ (chartRatioPolynomial2 S θ D b b' d₀) (MvPolynomial.map (algebraMap ℤ S.E) P)
  have key : ∀ {F : Type} [Field F] [Algebra S.k F] [Algebra S.E F] [IsScalarTower S.k S.E F]
      (x y : Fin (S.r + 1) → F), x b * y b' * aeval (Sum.elim x y) d₀ ≠ 0 →
      aeval (fun o => o.elim (aeval (Sum.elim x y) (chartDenominator2 S b b' d₀))⁻¹ (Sum.elim x y)) Q =
        R - aeval (Sum.elim x y) d₀ * aeval (chartRatioValues S θ D x y b b' (aeval (Sum.elim x y) d₀)) P := by
    intro F _ _ _ _ x y hxy
    have hf : (fun i => aeval (fun o => o.elim (aeval (Sum.elim x y) (chartDenominator2 S b b' d₀))⁻¹ (Sum.elim x y))
        (chartRatioPolynomial2 S θ D b b' d₀ i)) = chartRatioValues S θ D x y b b' (aeval (Sum.elim x y) d₀) :=
      funext (aeval_eq_cone_generators S θ D b b' d₀ x y hxy)
    simp only [Q, map_sub, map_mul, aeval_bind₁, aeval_map_algebraMap, map_natCast]
    rw [aeval_eq_cone_generators S θ D b b' d₀ x y hxy none, hf]
    rfl
  have h0 := h' Q (by rw [key X₀ Y₀ hW, ← hR, sub_self])
  rw [key x y hw] at h0
  exact sub_eq_zero.1 h0

end GroupLawGeneratorBounds
end ArithmeticResults.LogCotangent2
