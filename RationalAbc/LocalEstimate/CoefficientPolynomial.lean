import RationalAbc.LocalEstimate.Pairing

/-!
# From coefficient projections to a polynomial

The local construction supplies an action of the polynomial ring and two
finite families of operators. Pair each projected vector with a linear
functional to form a polynomial. Below the cutoff, acting on a vector
corresponds to multiplying its polynomial. The grid degree law controls
which monomials can occur.

We use an arbitrary subalgebra of endomorphisms. Only the two displayed
projection laws are needed here. The separate length estimate in P.M31216
enters later, after the vanishing argument.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.WeightedPoint
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support
open scoped NNReal

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M31216 · lines 67–71 · adapted
structure ProjectionData (p : ℕ) [Fact p.Prime] {ι : Type} (dep : ι → ℕ)
    {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
    (A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)) where
  grid : (WittCoordIdx dep → ℕ) →₀ A
  action : WittCoordinatePolynomial (ResidueField p) dep →ₐ[ResidueField p] A

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
  {A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)}

namespace ProjectionData
variable (Z : ProjectionData p dep A)

-- Project 11 · P.M32817 · lines 26–27 · adapted
open Classical in
def gridSum (s : Set (WittCoordIdx dep → ℕ)) : A :=
  Z.grid.sum fun i f => if i ∈ s then f else 0

def gridSpace (s : Set (WittCoordIdx dep → ℕ)) : Submodule (ResidueField p) (Unit → W) :=
  (⊤ : Submodule (ResidueField p) (Unit → W)).map
    (LinearMap.compLeft (Z.gridSum s).1 Unit)

-- Project 11 · P.M31216 · lines 85–89 · adapted
structure Projections (h : ℕ) where
  coeff : WittMultiIndex dep →₀ A
  degree : ∀ a t, coeff a * Z.grid t ≠ 0 → ∀ l,
    dualWeight p (indicatorWeight {l}) a = ∑ β ∈ coordinatesOver dep {l}, gridCoordinateWeight p t β
  linear : ∀ β a, dualWeight p 1 a ≤ h →
    coeff a * Z.action (X β) = if a β = 0 then 0 else coeff (a - Finsupp.single β 1)

end ProjectionData

variable {Z : ProjectionData p dep A} {h : ℕ}

-- Project 11 · P.M79791 · lines 100–195 · adapted
def coefficientPolynomial (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W) (v : W) :
    WittCoordinatePolynomial (ResidueField p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : A => f (g.1 v)) (by simp) ρ.coeff)

theorem coeff_coefficientPolynomial (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W)
    (v : W) (a : WittMultiIndex dep) : (coefficientPolynomial ρ f v).coeff a = f ((ρ.coeff a).1 v) := rfl

theorem coefficientPolynomial_add (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W)
    (v w : W) :
    coefficientPolynomial ρ f (v + w) = coefficientPolynomial ρ f v + coefficientPolynomial ρ f w := by
  ext a
  simp [coeff_coefficientPolynomial]

theorem coefficientPolynomial_smul (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W) (c : ResidueField p)
    (v : W) : coefficientPolynomial ρ f (c • v) = C c * coefficientPolynomial ρ f v := by
  ext a
  simp [coeff_coefficientPolynomial, coeff_C_mul]

theorem action_X_sub_mem (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W)
    (v : W) {N : ℝ} (hN : N ≤ h) (β : WittCoordIdx dep) :
    coefficientPolynomial ρ f ((Z.action (X β)).1 v) - X β * coefficientPolynomial ρ f v ∈
      dualWeightAtLeast p dep (ResidueField p) 1 N := by
  classical
  rw [dualWeightAtLeast, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : A => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, coeff_coefficientPolynomial, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, coeff_coefficientPolynomial]

theorem action_sub_mem (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W) {N : ℝ}
    (hN : N ≤ h) (φ : WittCoordinatePolynomial (ResidueField p) dep) :
    ∀ v, coefficientPolynomial ρ f ((Z.action φ).1 v) - φ * coefficientPolynomial ρ f v ∈
      dualWeightAtLeast p dep (ResidueField p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.action (C c) = algebraMap (ResidueField p) A c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.action.commutes c
    rw [hc, show (algebraMap (ResidueField p) A c).1 v = c • v from rfl, coefficientPolynomial_smul,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, coefficientPolynomial_add]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.action (X β)).1 v)) (mul_mem_dualWeightAtLeast φ (action_X_sub_mem ρ f v hN β))
      using 1
    ring

theorem pair_action {π : ∀ N : ℝ, WittCoordinatePolynomial (ResidueField p) dep →ₗ[ResidueField p]
      TruncatedDual p dep (ResidueField p) N}
    {E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep} (hd : Duality p dep (ResidueField p) π E) (ρ : Z.Projections h)
    (f : Module.Dual (ResidueField p) W) {N : ℝ} (hN : N ≤ h) (hNp : N ≤ p) (φ : WittCoordinatePolynomial (ResidueField p) dep)
    (v : W) : π N (coefficientPolynomial ρ f ((Z.action φ).1 v)) = π N (φ * coefficientPolynomial ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N hNp]
  exact action_sub_mem ρ f hN φ v

theorem coefficientPolynomial_support (ρ : Z.Projections h) (f : Module.Dual (ResidueField p) W)
    {s : Set (WittCoordIdx dep → ℕ)} {x : Unit → W} (hx : x ∈ (Z.gridSpace s).1) {Q : Set (WittMultiIndex dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, dualWeight p ω a = gridWeight p ω t) → a ∈ Q) :
    coefficientPolynomial ρ f (x ()) ∈ restrictSupport (ResidueField p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra haQ
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.coeff a * Z.gridSum s = 0 := by
    simp only [ProjectionData.gridSum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra hne
      exact haQ (hQ a t ht (dualWeight_eq_gridWeight (ρ.degree a t hne)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [coeff_coefficientPolynomial]
  change f ((ρ.coeff a).1 ((Z.gridSum s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

theorem pair_grid_eq_zero {π : ∀ N : ℝ, WittCoordinatePolynomial (ResidueField p) dep →ₗ[ResidueField p]
      TruncatedDual p dep (ResidueField p) N}
    {E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep} (hd : Duality p dep (ResidueField p) π E) (ρ : Z.Projections h)
    (f : Module.Dual (ResidueField p) W) {N : ℝ} (hNp : N ≤ p) {x : Unit → W}
    (hx : x ∈ (Z.gridSpace {t | N ≤ gridWeight p 1 t}).1) : π N (coefficientPolynomial ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N hNp]
  exact coefficientPolynomial_support ρ f hx fun a t ht hat => by
    change N ≤ dualWeight p 1 a
    rw [hat 1]
    exact ht


end RationalAbcReading.LocalEstimate
