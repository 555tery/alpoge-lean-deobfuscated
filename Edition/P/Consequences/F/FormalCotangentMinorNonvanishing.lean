/- Reading edition
Shows that nonzero formal cotangent minors and nonzero Jacobian determinants of their
ratios have nonzero constant coefficients under the stated specialization hypotheses.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
public import P.Consequences.F.FormalCotangentMinorsAndRatios
public import P.Consequences.F.FormalCotangentNumeratorBounds
public import P.Consequences.S.SpecializationAndFormalQuotientRule
public import P.Consequences.M.MinorAndJacobianSizeArithmetic
public import P.Consequences.I.ImplicitDerivativeDenominators
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section


noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

theorem formal_minor_constant_coeff_ne_zero {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {Index3 : Type} [Fintype Index3] {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ)
    (hD : DataOfSize2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (m : ℕ)
    (hm : ∀ i ∉ T, ArithmeticCore.V.Vojta.Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι) (hxSpec9 : x baseIndex12 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12))
    (hnew : ∀ h : MvPolynomial ι ℤ, ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : formalCotangentMinor ω o w indexedWittVariables ν I ≠ 0) :
    MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, hIndexJ, hA, hJx, hExists5⟩ :=
    LocalHeightEstimates.exists_bounded_implicit_derivative T polys5 x hx m hm hcard w hShiftX3 hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.r_succ_le_size; omega
  have hs := FormalSize.sized_formal_cotangent_minor (wittDen := A) hD hgm o indexedWittVariables baseIndex12 hxSpec9 hwBase hA hExists5 ν I
  exact hs.constant_coeff_ne_zero hw0 hJx hI fun P hP =>
    hnew P (hP.mono (FormalSize.minor_size_le_size_bound hm1 hn))

theorem ratio_jacobian_constant_coeff_ne_zero {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {Index3 : Type} [Fintype Index3]
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (hD : DataOfSize2 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (m : ℕ) (hm : ∀ i ∉ T, ArithmeticCore.V.Vojta.Bounded2 m (polys5 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι)
    (hxSpec9 : x baseIndex12 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12))
    (hnew : ∀ h : MvPolynomial ι ℤ, ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (formalCotangentMinor ω o w indexedWittVariables ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, hIndexJ, hA, hJx, hExists5⟩ :=
    LocalHeightEstimates.exists_bounded_implicit_derivative T polys5 x hx m hm hcard w hShiftX3 hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.r_succ_le_size; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra hNonzero
    exact hR (Matrix.det_zero_of_column_eq hNonzero fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := formalCotangentMinor ω o w indexedWittVariables ν
  have hs := fun I => FormalSize.sized_formal_cotangent_minor (wittDen := A) hD hgm o indexedWittVariables baseIndex12 hxSpec9 hwBase hA hExists5 ν I
  have hDetAux4 := FormalSize.Sized2.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).pderiv2 hcard hIndexJ hA hExists5 (C j))).sub2
      ((hs (R i)).mul ((hs I₀).pderiv2 hcard hIndexJ hA hExists5 (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (formalMinorRatio ω o w indexedWittVariables ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, formalMinorRatio]
    rw [FormalSize.sq_mul_pderiv_mul_inv h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at hDetAux4
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := hDetAux4.constant_coeff_ne_zero hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (FormalSize.ratio_jacobian_size_le_size_bound hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end ArithmeticResults.GeneratedCotangent2
