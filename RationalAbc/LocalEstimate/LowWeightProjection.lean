import RationalAbc.LocalEstimate.PairConstraints
import RationalAbc.LocalEstimate.Scale

/-!
# Vanishing of low-weight coefficient projections

Test a projection with an arbitrary linear functional. The corresponding
coefficient polynomial has small dual weight on U. After multiplying by
the point representative E z it annihilates both terms of the assumed
cover of the truncated space. Hence it lies in the kernel. Cancellation
of E z rules out every coefficient strictly below the cutoff.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.WeightedPoint
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support
open scoped NNReal

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M79791 · lines 313–331 · adapted
-- Separate the three numerical consequences used by the pairing argument.
theorem projection_cutoffs {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) {n : ℕ} {a e σ : ℝ}
    (sizes : ScaleConditions (Fintype.card (WittCoordIdx dep)) n a e σ)
    (hp : σ ^ 3 ≤ p) :
    let P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
    (1 - e) * P.N ≤ p ∧ (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) ∧
      ∀ T : Finset ι, ((coordinatesOver dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := by
  obtain ⟨h80, hΔ, h2, hN, -, -, hσn, -⟩ := scale_inequalities _ n a e σ _ sizes rfl
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by exact_mod_cast sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast sizes.order
  have he := sizes.tolerance
  have hbn : (1 : ℝ) ≤ Fintype.card (WittCoordIdx dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have hNpos : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le hNpos
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have hNp : (1 - e) * P.N ≤ p := by linarith [hp, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have hNh : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((coordinatesOver dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((coordinatesOver dep T).card : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hΔpos : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard hΔpos, (coordinatesOver dep T).card.cast_nonneg (α := ℝ)]
  exact ⟨hNp, hNh, hT⟩

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
  {A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)}
  {Z : ProjectionData p dep A} {h : ℕ}
variable {π : ∀ N : ℝ, WittCoordinatePolynomial (ResidueField p) dep →ₗ[ResidueField p]
    TruncatedDual p dep (ResidueField p) N}
  {E : (ι → ℤ) → WittCoordinatePolynomial (ResidueField p) dep}

-- Project 11 · P.M57609 · lines 71–75 · adapted
-- Project 11 · P.M79791 · lines 311–363 · adapted
-- Keep the duality and lift hypotheses explicit and allow any h covering the cutoff.
theorem low_weight_projection_vanishes
    (hd : Duality p dep (ResidueField p) π E) (ρ : Z.Projections h)
    {P : BoxParameters} {e : ℝ}
    {O : Submodule (ResidueField p) (Unit → W)}
    {Cspace : (ι → ℝ≥0) → ℝ → Submodule (ResidueField p) (Unit → W)}
    (hNh : (1 - e) * P.N ≤ h) (hNp : (1 - e) * P.N ≤ p)
    (hO : O ≤ Z.gridSpace {t | (1 - e) * P.N ≤ gridWeight p 1 t})
    (hWeight : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → Cspace ω γ ≤
      Z.gridSpace {t | (γ - e) * P.N ≤ gridWeight p (fun l => (ω l : ℝ)) t ∨
        (1 - e) * P.N ≤ gridWeight p 1 t})
    (hT : ∀ T : Finset ι, ((coordinatesOver dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (z : ι → ℤ) (K : LatticeExpression (Constraint ι (ι → ℤ)))
    (U : Submodule (ResidueField p) (Unit → W)) (hK : K.everyAtom admissible)
    (hCover : weightBelow p dep (ResidueField p) 1 ((1 - e) * P.N) ≤
      cutoffConstraints p dep P.N ((1 - e) * P.N)
        (.inf (K.map (adjustThreshold e)) (.atom (.atPoint z Finset.univ (2 * e)))))
    (hU : U ≤ Z.gridSpace {t | gridWeight p 1 t ≤ 2 * e * P.N})
    (hUK : U.map (LinearMap.compLeft (Z.action (E z)).1 Unit) ≤
      K.eval (Z.liftConstraint P E O Cspace))
    (c : WittMultiIndex dep) (hc : dualWeight p 1 c < (1 - e) * P.N) :
    U.map (LinearMap.compLeft (ρ.coeff c).1 Unit) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Submodule.mem_bot]
  funext u
  change (ρ.coeff c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (ResidueField p)]
  intro f
  -- It suffices to kill the product with E z, whose constant coefficient is one.
  have key : coefficientPolynomial ρ f (x ()) ∈ dualWeightAtLeast p dep (ResidueField p) 1 ((1 - e) * P.N) := by
    refine cancel_mem_dualWeightAtLeast (hd.point_constant z) ?_
    rw [← hd.ker _ hNp, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    -- The cover separates the lattice expression from the single point condition.
    have hF' : F ∈ cutoffConstraints p dep P.N ((1 - e) * P.N) (K.map (adjustThreshold e)) ⊔
      (translatedWeightAbove dep (ResidueField p) (integerWittPoint p (ResidueField p) z)
        (indicatorWeight Finset.univ) (2 * e * P.N) ⊓
        weightBelow p dep (ResidueField p) 1 ((1 - e) * P.N)) := hCover hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := cutoffConstraints_le _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : truncatedSpace p dep (ResidueField p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : coefficientPolynomial ρ f (x ()) ∈
        dualWeightAtMost p dep (ResidueField p) (indicatorWeight Finset.univ) (2 * e * P.N) :=
      coefficientPolynomial_support ρ f (hU hx) fun a t ht hat => by
        change dualWeight p (indicatorWeight Finset.univ) a ≤ 2 * e * P.N
        have h1 : indicatorWeight (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicatorWeight]
        rw [hat, h1]
        exact ht
    rw [point_pairing_eq_zero hd hNp z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← pair_action hd ρ f hNh hNp]
    exact pair_constraints_eq_zero hd ρ f hNh hNp hO hWeight hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra hne
  exact not_le.2 hc (((mem_restrictSupport_iff (ResidueField p)).1 key)
    (mem_support_iff.2 (by rwa [coeff_coefficientPolynomial])))

end RationalAbcReading.LocalEstimate
