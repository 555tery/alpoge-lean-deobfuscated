import RationalAbc.Elimination.Support
import RationalAbc.Elimination.EliminateVariable
import RationalAbc.Elimination.ProductWeights
import RationalAbc.Elimination.IdealPowerDerivative
import Mathlib

/-!
# Removing a higher Witt coordinate

Project 11, P.M81542. Original mathematics: Alpöge–Anonymous–Claude.
Assume there is no nonzero witness after deleting y. A prime ideal
avoiding the remaining supported polynomials then contains the
larger derivative ideal. The controlled ideal power gives a suitable
irreducible factor F in that prime. A nonzero level-zero derivative
G also belongs to the prime but has lower weight, so F cannot divide G.
Eliminating y from the pair produces a forbidden supported witness.

The original eight inputs remain explicit. The already merged algebraic
inputs are imported; the four pending interfaces are spelled exactly
as in the separate packets and will be consolidated before integration.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 9–10
def ClosedCoordinateSupport {r n : ℕ} (S : Set (WittCoordIdx (constantDepth r n))) : Prop :=
  ∀ v ∈ S, ∀ u : WittCoordIdx (constantDepth r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

-- Project 11 · P.M00775 · lines 12–13
def HasSupportedWitness {K : Type} [Field K] {r n : ℕ} (J : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (S : Set (WittCoordIdx (constantDepth r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ MvPolynomial.supported K S

-- Project 11 · P.M00775 · lines 18–20
def DerivativePreservesClosedSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (WittCoordIdx (constantDepth r n))), ClosedCoordinateSupport S →
    ∀ I, ∀ F ∈ MvPolynomial.supported K S, wittDerivative p K I F ∈ MvPolynomial.supported K S

-- Project 11 · P.M00775 · lines 28–32
def PowerBoundForClosedSupport : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (WittCoordIdx (constantDepth r (m + 1))))
    (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ), ClosedCoordinateSupport S → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    HasSupportedWitness (derivativeIdeal p c Q) S → ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ MvPolynomial.supported K S ∧
      R ∈ derivativeIdeal p (c + δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

-- Project 11 · P.M00775 · lines 43–46
def IrreducibleFactorCriterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (WittCoordinatePolynomial K (constantDepth r n))) (R : WittCoordinatePolynomial K (constantDepth r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ weightAtMost p _ K 1 (p * θ) → DerivativesInIdeal p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, DerivativesInIdeal p q (indexWeight p 1 a / p) F

-- Project 11 · P.M00775 · lines 48–50
def NonzeroLevelZeroDerivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : WittCoordIdx (constantDepth r n), v.1.2 = 0 ∧ wittDerivative p K (single v 1) F ≠ 0

-- Project 11 · P.M00775 · lines 52–56
def RemoveHigherCoordinate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (WittCoordIdx (constantDepth r (m + 1)))) (y : WittCoordIdx (constantDepth r (m + 1))) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    ClosedCoordinateSupport S → y.1.2 ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → HasSupportedWitness (derivativeIdeal p c Q) S → HasSupportedWitness (derivativeIdeal p (c + 2 * δ) Q) (S \ {y})

-- Project 11 · P.M00775 · lines 87–88
def RemoveHigherCoordinateFromInputs : Prop := DerivativePreservesClosedSupport → DivisorPreservesSupport → EliminateVariableFromPair → ProductWeightExtremes → PowerBoundForClosedSupport →
  IdealPowerDerivativeBound → IrreducibleFactorCriterion → NonzeroLevelZeroDerivative → RemoveHigherCoordinate

-- Project 11 · P.M81542 · line 9 · adapted
private theorem remove_unused_coordinate {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ MvPolynomial.supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ MvPolynomial.supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

-- Project 11 · P.M81542 · line 20 · adapted
private theorem level_zero_weight_le_higher {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : WittCoordIdx (constantDepth r n)} (hvzero : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * coordWeight p v ≤ coordWeight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [coordWeight, constantDepth, hvzero, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

-- Project 11 · P.M81542 · line 28 · adapted
private theorem coordinate_weight_le_indexWeight {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : WittCoordIdx (constantDepth r n)} {a : WittMultiIndex (constantDepth r n)}
    (ha : a y ≠ 0) : coordWeight p y ≤ indexWeight p 1 a := by
  have h := indexWeight_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, unitWeight_single] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := unitWeight_nonneg (p := p) (a.erase y)
  have h3 := coordWeight_pos (p := p) y
  nlinarith

-- Project 11 · P.M81542 · line 37 · adapted
theorem remove_higher_coordinate : RemoveHigherCoordinateFromInputs := by
  intro hDerivativeSupport dvd two ext pow hPowerDerivative hFactor hLevelZero p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hδγ he hp hWitness
  classical
  by_contra hnot
  let M : Submonoid (WittCoordinatePolynomial K (constantDepth r (m + 1))) :=
    { carrier := {x | x ∈ MvPolynomial.supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (derivativeIdeal p (c + 2 * δ) Q : Set (WittCoordinatePolynomial K (constantDepth r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hxM => hnot ⟨x, hx, hxM.2, hxM.1⟩
  obtain ⟨q, hq, hIdeal, hPrimeDisjoint⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ MvPolynomial.supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hPrimeDisjoint hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hRne, hRS, hRpower, hRweight⟩ := pow p K r m S Q c γ δ e hS hQ hδ hδγ he hWitness
  have hRderivatives : DerivativesInIdeal p q (ρ * δ) R := by
    refine hPowerDerivative p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hRpower
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hIdeal
  have hRbound : R ∈ weightAtMost p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have hBound : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hRealBound : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast hBound
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hRweight a ha).trans hRealBound
  obtain ⟨F, hFirr, hFdiv, hFderivatives⟩ := hFactor p K r (m + 1) q R (ρ * δ) hq hRne hRbound hRderivatives
  have hF0 : F ≠ 0 := hFirr.ne_zero
  have hFS : F ∈ MvPolynomial.supported K S := dvd _ K S F R hRne hRS hFdiv
  have hFsupport : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hFq : F ∈ q := by
    obtain ⟨a, ha⟩ := hFsupport
    have h := hFderivatives a ha 0 (by
      rw [Certificates.indexWeight_zero]
      exact div_nonneg (unitWeight_nonneg a) hp0.le)
    rwa [derivative_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hFq (remove_unused_coordinate hFS h))
  obtain ⟨v, hvzero, hGne⟩ := hLevelZero p K r (m + 1) F hFirr
  set G := wittDerivative p K (Finsupp.single v 1) F with hG
  have hWeightV : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
    rw [unitWeight_single, Nat.cast_one, one_mul]
  have hGq : G ∈ q := by
    refine hFderivatives a ha _ ?_
    rw [hWeightV, le_div_iff₀ hp0, mul_comm]
    exact (level_zero_weight_le_higher hvzero hy).trans (coordinate_weight_le_indexWeight hay)
  have hGS : G ∈ MvPolynomial.supported K S := hDerivativeSupport p K r (m + 1) S hS _ F hFS
  have hNotDiv : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hFsupport (indexWeight p 1)
    have hFweight : F ∈ weightAtMost p _ K 1 (F.support.sup' hFsupport (indexWeight p 1)) :=
      mem_weightAtMost_iff.2 fun b hb => Finset.le_sup' (indexWeight p 1) hb
    have hGweight := derivative_weightAtMost (Finsupp.single v 1) hFweight
    have hHne : H ≠ 0 := by
      rintro rfl
      exact hGne (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hHne)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * coordWeight p u) F H a₁ ha₁ b hb).2
    change indexWeight p 1 a₁ + indexWeight p 1 b ≤ indexWeight p 1 d at hle
    rw [← hH] at hd
    have hWeightD := mem_weightAtMost_iff.1 hGweight d hd
    rw [hWeightV, ht] at hWeightD
    have := unitWeight_nonneg (p := p) b
    have := coordWeight_pos (p := p) v
    linarith
  obtain ⟨H, hHspan, hHne, hHS⟩ := two _ K S y F G hFirr hFS hGS hNotDiv
  have hHq : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hFq, hGq⟩)) hHspan
  exact hHne (hout H hHq hHS)

-- Supply the four already merged inputs, leaving the four pending ones explicit.
theorem remove_higher_coordinate_from_remaining
    (hs : DerivativePreservesClosedSupport) (hp : PowerBoundForClosedSupport)
    (hf : IrreducibleFactorCriterion) (hd : NonzeroLevelZeroDerivative) :
    RemoveHigherCoordinate :=
  remove_higher_coordinate hs divisor_preserves_support eliminate_variable_from_pair
    product_weight_extremes hp ideal_power_derivative_bound hf hd

end RationalAbcReading.Elimination
