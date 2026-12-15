import RationalAbc.LocalEstimate.DualWeights
import RationalAbc.LocalEstimate.Constraints

/-!
# Vanishing for the two kinds of constraints

The two annihilator identities in Duality give the vanishing of the
pairing on each kind of leaf. The cutoff common to the leaves is
preserved by both lattice operations.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M79791 · lines 199–229
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, WittCoordinatePolynomial (ResidueField p) dep →ₗ[ResidueField p]
    TruncatedDual p dep (ResidueField p) N}
  {E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep}

theorem point_pairing_eq_zero (hd : Duality p dep (ResidueField p) π E) {N : ℝ} (hNp : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : WittCoordinatePolynomial (ResidueField p) dep}
    (hg : g ∈ dualWeightAtMost p dep (ResidueField p) (indicatorWeight T) θ)
    {F : WittCoordinatePolynomial (ResidueField p) dep}
    (hF : F ∈ truncatedSpace p dep (ResidueField p) N)
    (hvanish : F ∈ translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) z) (indicatorWeight T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      truncatedAnnihilator p dep (ResidueField p) N
        (translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) z) (indicatorWeight T) θ) := by
    rw [← hd.map_point N hNp z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (ResidueField p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hvanish

theorem weight_pairing_eq_zero (hd : Duality p dep (ResidueField p) π E) {N : ℝ} (hNp : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : WittCoordinatePolynomial (ResidueField p) dep}
    (hg : g ∈ dualWeightAtLeast p dep (ResidueField p) τ γ)
    {F : WittCoordinatePolynomial (ResidueField p) dep}
    (hF : F ∈ truncatedSpace p dep (ResidueField p) N)
    (hbelow : F ∈ weightBelow p dep (ResidueField p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ truncatedAnnihilator p dep (ResidueField p) N (weightBelow p dep (ResidueField p) τ γ) := by
    rw [← hd.map_weight N hNp τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ hbelow

omit [Fintype ι] in
theorem cutoffConstraints_le (N N' : ℝ) (K : LatticeExpression (Constraint ι (ι → ℤ))) :
    cutoffConstraints p dep N N' K ≤ weightBelow p dep (ResidueField p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

end RationalAbcReading.LocalEstimate
