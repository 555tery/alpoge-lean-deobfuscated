/- Reading edition
Defines the proposition asserting that evaluating the scale lattice expressions for the
main box, lower part and both constraint kinds matches the corresponding Gaussian
filtration subspaces under parameter matching.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.CoordinateModels.H.HeightsStatementAssembly

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (GaussianFiltrationData AffineWeightedSystem Orthogonal2 AsympMonotone WittLiftWithBasis coordLevel coordinatesOverSlots ratIndicator uniform_rel_eval_approx exists_scaled_parameters eventually_nonempty_geometric_lift
  nonempty_witt_lift_of_degree_cutoff atomCount)

structure ScaleEvalCompatibility : Prop where
  eval_M_eq_geometric_M : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
    {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling}
    {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ →
      (InfiniteDepthScaling.M dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.interp.M P
  eval_lower_eq_geometric_lower : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
    {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling}
    {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
      (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → ZMod (p ^ n))).eval (stageSubspace ζ E σ) = d.interp.CoordPolynomial P
  eval_shift_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
    {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling}
    {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (InfiniteDepthScaling.S dep s (.t z T θ)).eval (stageSubspace ζ E σ) =
        d.interp.M P ⊓ d.interp.Y (fun β => ((z β.1.1).val : ℤ)) (ratIndicator (coordinatesOverSlots dep T)) 0
          ((coordinatesOverSlots dep T).card * P.A - θ * P.N) ⊔ d.interp.CoordPolynomial P
  eval_weight_constraint : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {κ : ℝ}
    {E : IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod (p ^ n)} (d : GaussianFiltrationData ζ κ (coordLevel dep) E) {σ : ℝ} {s : InfiniteDepthScaling}
    {P : Orthogonal2}, Nonempty (SignedDigitExpansion dep) → P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (InfiniteDepthScaling.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (stageSubspace ζ E σ) =
        d.interp.M P ⊓ d.interp.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.interp.CoordPolynomial P
  translatedWeight_val_reduce : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
          (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) y) w θ =
        CoordinateModels.WittPolynomials.translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
          (CoordinateModels.WittPolynomials.integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p)
            fun l => ((y l : ZMod (p ^ n)).val : ℤ)) w θ

end ArithmeticCore.G
