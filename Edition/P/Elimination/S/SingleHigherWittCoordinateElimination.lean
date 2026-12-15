/- Reading edition
Combines support preservation, two-polynomial elimination, product weight bounds, and
derivative estimates to derive the elimination step for one higher Witt coordinate.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WeightedWittEliminationIdeals

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem supported_diff_of_exponent_zero {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_mul_lowest_weight_le_higher {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : CoordIndex (constantDepth r n)}
    (hWitness : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * coordWeight p v ≤ coordWeight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [coordWeight, constantDepth, hWitness, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem coord_weight_le_index_weight {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : CoordIndex (constantDepth r n)}
    {a : WittMultiIndex (constantDepth r n)}
    (ha : a y ≠ 0) : coordWeight p y ≤ indexWeight p 1 a := by
  have h := multiIndexWeight_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, PolynomialElimination.multiIndexWeight_single] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := PolynomialElimination.unit_index_weight_nonneg (p := p) (a.erase y)
  have h3 := coord_weight_pos (p := p) y
  nlinarith

theorem removeHigherCoordinate : CoordinateRemovalCriterion := by
  intro hShiftDerivation dvd two ext pow hSum hAuxiliary hPreparation p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hUpper he hp hInf
  classical
  by_contra hnot
  let M : Submonoid (CoordPolynomial K (constantDepth r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (derivativeIdeal p (c + 2 * δ) Q : Set (CoordPolynomial K (constantDepth r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hRightMem => hnot ⟨x, hx, hRightMem.2, hRightMem.1⟩
  obtain ⟨q, hq, hLeQ, hQDisjoint⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hQDisjoint hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hRBound, hRS, hRProp, hRExtra⟩ := pow p K r m S Q c γ δ e hS hQ hδ hUpper he hInf
  have hRelR : DerivativesInIdeal p q (ρ * δ) R := by
    refine hSum p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hRProp
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hLeQ
  have hRWeight : R ∈ weightAtMost p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have hFactorialProdLe : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hFactorialProdCastLe : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast hFactorialProdLe
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hRExtra a ha).trans hFactorialProdCastLe
  obtain ⟨F, hIrred, hFDvdR, hFProp⟩ := hAuxiliary p K r (m + 1) q R (ρ * δ) hq hRBound hRWeight hRelR
  have hF0 : F ≠ 0 := hIrred.ne_zero
  have hFSupported : F ∈ supported K S := dvd _ K S F R hRBound hRS hFDvdR
  have hSupportNonempty : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hFMemQ : F ∈ q := by
    obtain ⟨a, ha⟩ := hSupportNonempty
    have h := hFProp a ha 0 (by
      rw [PolynomialElimination.indexWeight_zero]
      exact div_nonneg (PolynomialElimination.unit_index_weight_nonneg a) hp0.le)
    rwa [D_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hFMemQ (supported_diff_of_exponent_zero hFSupported h))
  obtain ⟨v, hVSpec, hVExtra⟩ := hPreparation p K r (m + 1) F hIrred
  set G := D p K (Finsupp.single v 1) F with hG
  have hSingleWeight : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
    rw [PolynomialElimination.multiIndexWeight_single, Nat.cast_one, one_mul]
  have hGMemQ : G ∈ q := by
    refine hFProp a ha _ ?_
    rw [hSingleWeight, le_div_iff₀ hp0, mul_comm]
    exact (prime_mul_lowest_weight_le_higher hVSpec hy).trans (coord_weight_le_index_weight hay)
  have hGSupported : G ∈ supported K S := hShiftDerivation p K r (m + 1) S hS _ F hFSupported
  have hFNotDvdG : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hSupportNonempty (indexWeight p 1)
    have hFWeightSup : F ∈ weightAtMost p _ K 1 (F.support.sup' hSupportNonempty (indexWeight p 1)) :=
      mem_weightAtMost_iff.2 fun b hb => Finset.le_sup' (indexWeight p 1) hb
    have hSingleEstimate := deriv_mem_weightedDegLe (Finsupp.single v 1) hFWeightSup
    have hHNeZero2 : H ≠ 0 := by
      rintro rfl
      exact hVExtra (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hHNeZero2)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * coordWeight p u) F H a₁ ha₁ b hb).2
    change indexWeight p 1 a₁ + indexWeight p 1 b ≤ indexWeight p 1 d at hle
    rw [← hH] at hd
    have hDWeight := mem_weightAtMost_iff.1 hSingleEstimate d hd
    rw [hSingleWeight, ht] at hDWeight
    have := PolynomialElimination.unit_index_weight_nonneg (p := p) b
    have := coord_weight_pos (p := p) v
    linarith
  obtain ⟨H, hHMemSpan, hHNeZero2, hHSpec2⟩ := two _ K S y F G hIrred hFSupported hGSupported hFNotDvdG
  have hHMemQ : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hFMemQ, hGMemQ⟩)) hHMemSpan
  exact hHNeZero2 (hout H hHMemQ hHSpec2)

end ArithmeticCore.PolynomialElimination
