/- Reading edition
Transfers complex formulas for quotient curve invariants at j = 0 and j = 1728 by
specializing prime-order torsion points and the coordinates of their multiples.
-/

module
public import P.Consequences.S.SpecialJQuotientInvariantReductions

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def yCoord {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma exists_nonsingular_eq_some {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (yCoord P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma some_congr {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma equation_of_injective_map (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma slope_map_eq (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have hYY : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ hYY
    have hNonzero : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ hNonzero
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have hSigmaY : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl hSigmaY, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have hNonzero : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ hNonzero
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have hSigmaEq2 : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => hSigmaEq2 h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne hSigmaEq2, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma specialize_affine_add_eq_some (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, hEllMem5, hEllBound3, hxy'⟩ := slope_map_eq τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, hThirdAux2⟩ := Point.some.inj hsum
  rw [hEllMem5, map_addX] at hx₃
  rw [hEllMem5, map_addY] at hThirdAux2
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have hScale8 : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ hThirdAux2).symm
  exact some_congr (by rw [hEllBound3, map_addX, ex]) (by rw [hEllBound3, map_addY, hScale8])

private lemma specialize_affine_add_eq_zero (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

private lemma specialize_prime_order_multiples (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (EffectiveAlgebra : WeierstrassCurve K) (hW : W.map τ = EffectiveAlgebra) (HasThreeStepBoxReduction :
        WeierstrassCurve L) (hW8 : W.map σ = HasThreeStepBoxReduction)
    (T : EffectiveAlgebra.toAffine.Point) (hValEq : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := EffectiveAlgebra.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : HasThreeStepBoxReduction.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW hW8
  have hMapDeltaNe : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero hMapDeltaNe).mp (equation_of_injective_map τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact specialize_affine_add_eq_some τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← hValEq, addOrderOf_nsmul_eq_zero]
  exact specialize_affine_add_eq_zero τ σ W hτ _ _ hsum

end Transfer

private noncomputable def quotientCurveFromXCoords {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma quotient_curve_eq_map_from_x_coords {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    cyclicQuotientCurve WF p T = (quotientCurveFromXCoords W x h p).map σ := by
  subst hW
  have hSigmaHalf : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : torsionQuadraticSum (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [torsionQuadraticSum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : torsionCubicSum (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [torsionCubicSum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [cyclicQuotientCurve, quotientCurveFromXCoords, ht, hw, hSigmaHalf, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma familyCurve_zero_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (specialJFamily j₀ (0 : R)).map f = specialJFamily j₀ (0 : S) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma familyCurve_zero_discr_ne_zero2 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (specialJFamily j₀ (0 : K)).Δ ≠ 0 := by
  unfold specialJFamily
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma exists_subalgebra_complex_model {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (specialJFamily j₀ (0 : K)).toAffine.Point) (hValEq : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (specialJFamily j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (evalHom4 eA : A), addOrderOf T' = p ∧ (evalHom4 : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (specialJFamily j₀ (0 : K)).Δ ≠ 0 := familyCurve_zero_discr_ne_zero2 j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => yCoord (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (specialJFamily j₀ (0 : K)).Δ⁻¹} with hSZero
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (specialJFamily j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have hSFinite : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite hSFinite
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have measurableSpace2 : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have hDigitSumMem : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have hInvMem34 : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have hYInvMem : ∀ k < p, (Y k - (specialJFamily j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let AlgebraicOrbits : WeierstrassCurve A := specialJFamily j₀ (0 : A)
  have hWAux5 : AlgebraicOrbits.map τ = specialJFamily j₀ (0 : K) := familyCurve_zero_map τ j₀
  have hMapTau2 : AlgebraicOrbits.toAffine.map τ = (specialJFamily j₀ (0 : K)).toAffine := hWAux5
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, measurableSpace2 k h⟩ else 0
  let Y_eq_A : ℕ → A := fun k => if h : k < p then ⟨Y k, hDigitSumMem k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (Y_eq_A k) = Y k := fun k hk => by simp [Y_eq_A, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (specialJFamily j₀ (0 : K)).toAffine) (τ (xA k)) (τ (Y_eq_A k)) h := by
    intro k hk hkp
    have hNonzero : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [hValEq]; exact hkp)
    obtain ⟨h, e⟩ := exists_nonsingular_eq_some _ hNonzero
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp hNonzero
    rw [map_sub, hxA k hkp, hxA 1 hp1] at hNonzero
    refine IsUnit.of_mul_eq_one ⟨_, hInvMem34 k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ hNonzero
  have hu₂ : ∀ k, 0 < k → k < p → τ (Y_eq_A k - AlgebraicOrbits.toAffine.negY (xA k) (Y_eq_A k)) ≠ 0 →
      IsUnit (Y_eq_A k - AlgebraicOrbits.toAffine.negY (xA k) (Y_eq_A k)) := by
    intro k _ hkp hNonzero
    rw [map_sub, ← map_negY, hMapTau2, hxA k hkp, hyA k hkp] at hNonzero
    refine IsUnit.of_mul_eq_one ⟨_, hYInvMem k hkp⟩ (Subtype.ext ?_)
    change τ (Y_eq_A k - AlgebraicOrbits.toAffine.negY (xA k) (Y_eq_A k)) *
      (Y k - (specialJFamily j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, hMapTau2, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ hNonzero
  have hDeltaUnit : IsUnit AlgebraicOrbits.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(specialJFamily j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [hSZero])⟩ (Subtype.ext ?_)
    change τ AlgebraicOrbits.Δ * (specialJFamily j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, hWAux5]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [hSZero])⟩
  have heAux3 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [hSZero])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', hLeT2⟩ := specialize_prime_order_multiples τ ρ AlgebraicOrbits hτ p hp _ hWAux5
    (specialJFamily j₀ (0 : ℂ)) (familyCurve_zero_map ρ j₀) T hValEq xA Y_eq_A hxy hDeltaUnit hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [hSZero])⟩, eA, hT', rfl, rfl, (heAux3.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, hLeT2 k hk hkp⟩⟩

private lemma not_dvd_of_dvd_mul_add_one {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem special_curve_invariants_of_complex
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (specialJFamily j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    SpecialJQuotientInvariants := by
  intro K _ _ p j₀ a b l θ T₀ hp hFifth hAlong hValEq hMeasure
  have hl : ¬ p ∣ l := by
    rcases hAlong with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact not_dvd_of_dvd_mul_add_one hp l (by rw [← sq]; exact hdvd)
    · exact not_dvd_of_dvd_mul_add_one hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (thetaParam : ℂ) (T' : (specialJFamily j₀ (0 : ℂ)).toAffine.Point), SpecialJPrimeNormData p j₀ a b l thetaParam →
        addOrderOf T' = p → (l • T').xRep 0 = specialJAutomorphismX j₀ thetaParam (T'.xRep 0) →
        E ℂ thetaParam (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T').c₄
          (cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₄
        (cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra hNonzero
    obtain ⟨A, ρ, T', xA, evalHom4, eA, hT', hThetaMem, heAux3, hComp3, hx⟩ :=
      exists_subalgebra_complex_model j₀ p hp T₀ hValEq θ _ hNonzero
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := quotientCurveFromXCoords (specialJFamily j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : cyclicQuotientCurve (specialJFamily j₀ (0 : K)) p T₀ = V.map τ :=
      quotient_curve_eq_map_from_x_coords τ _ _ (familyCurve_zero_map τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have hCoverSupport : cyclicQuotientCurve (specialJFamily j₀ (0 : ℂ)) p T' = V.map ρ :=
      quotient_curve_eq_map_from_x_coords ρ _ _ (familyCurve_zero_map ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A evalHom4 V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A evalHom4 V.c₄ V.c₆)
      rw [heAux3, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ evalHom4 = θ from hThetaMem]
    apply hComp3
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← hCoverSupport]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have hXTransform : ((xA r : A) : K) = specialJAutomorphismX j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← hMeasure, hlr T₀ hValEq]
    apply hz
    · rcases hAlong with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have hCubicRoot : evalHom4 ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (evalHom4 : K) ^ 2 + 1 = 0
          rw [hThetaMem, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ hCubicRoot
      · have hCubicRoot : evalHom4 ^ 2 + evalHom4 + 1 = 0 := Subtype.val_injective (by
          change (evalHom4 : K) ^ 2 + (evalHom4 : K) + 1 = 0
          rw [hThetaMem, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ hCubicRoot
    · exact hT'
    · have hFirst : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, hFirst]
      unfold specialJAutomorphismX at hXTransform ⊢
      split_ifs at hXTransform ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact hXTransform)
        rw [this, map_neg]
      · have : xA r = evalHom4 * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (evalHom4 : K) * ((xA 1 : A) : K)
          rw [hThetaMem]
          exact hXTransform)
        rw [this, map_mul]
  rcases hAlong with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have hSix2 := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun thetaParam T' hParam9 hT' hXTransform => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l thetaParam T' hp hFifth hParam9 hT' hXTransform
      rcases h with ⟨-, -, -, h6⟩ | ⟨h0, -⟩
      · exact h6
      · norm_num at h0
    have hEstimate12 := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun thetaParam T' hParam9 hT' hXTransform => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l thetaParam T' hp hFifth hParam9 hT' hXTransform
        have hContAux : thetaParam ^ 2 + 1 = 0 := by
          rcases hParam9 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, hInt2, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - thetaParam) * (θ' + thetaParam) = 0 := by linear_combination hInt2 - hContAux
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = thetaParam by linear_combination    h]
            ring
          · rw [h4, show θ' = -thetaParam by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp hEstimate12 with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, hSix2⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, hSix2⟩⟩
  · have hEstimate12 := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun thetaParam T' hParam9 hT' hXTransform => by
      obtain ⟨θ', h⟩ := hC p 0 a b l thetaParam T' hp hFifth hParam9 hT' hXTransform
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have hSix2 := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun thetaParam T' hParam9 hT' hXTransform => by
        obtain ⟨θ', h⟩ := hC p 0 a b l thetaParam T' hp hFifth hParam9 hT' hXTransform
        have hContAux : thetaParam ^ 2 + thetaParam + 1 = 0 := by
          rcases hParam9 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, hInt2, -, h6⟩
        · norm_num at h0
        · have hm : (θ' - thetaParam) * (θ' + thetaParam + 1) = 0 := by linear_combination hInt2 - hContAux
          rcases mul_eq_zero.mp hm with h | h
          · rw [h6, show θ' = thetaParam by linear_combination h]
            ring
          · rw [h6, show θ' = -1 - thetaParam by linear_combination h]
            ring
    rcases mul_eq_zero.mp hSix2 with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, hEstimate12, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, hEstimate12, by linear_combination h⟩⟩

end ArithmeticResults
