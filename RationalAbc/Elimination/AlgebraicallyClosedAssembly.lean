import RationalAbc.Certificates
import Mathlib

/-!
# Elimination over an algebraically closed field

Project 11, P.M04806. Original mathematics: Alpöge–Anonymous–Claude.
Combine level-zero reduction, ideal-power descent and homogeneous lifting.
The normalized weight becomes an integer weight after multiplying by
p^m. Descend from the ideal power, project onto a nonzero homogeneous
component, and apply the level-zero lift with derivative budget at most r.
Use the existing Certificates.EliminationOver target and degree bound.
The three original inputs remain hypotheses; their separate proof
packets will be connected after verification.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 7–8
private def assemblyWeightBound {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

-- Project 11 · P.M90124 · lines 83–87
def IdealPowerDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p] (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 → R ∈ MvPolynomial.supported K S →
    R ∈ J ^ ρ → assemblyWeightBound w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ MvPolynomial.supported K S ∧ G ∈ J ∧ assemblyWeightBound w G ((Fintype.card σ + 2) * c)

-- Project 11 · P.M00775 · lines 58–62
def ReduceToLevelZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ MvPolynomial.supported K {v | v.1.2 = 0} ∧
      R ∈ derivativeIdeal p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

-- Project 11 · P.M00775 · lines 64–68
def HomogeneousLiftFromLevelZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : WittCoordinatePolynomial K (constantDepth r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ MvPolynomial.supported K {v | v.1.2 = 0} → G ∈ exactWeight p _ K 1 γ →
    ∃ (I : WittMultiIndex (constantDepth r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), indexWeight p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ liftForm p _ K h = wittDerivative p K I G

-- Project 11 · P.M00775 · lines 83–83
def EliminationOverAlgebraicClosure : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], EliminationOver p K

-- Project 11 · P.M00775 · lines 93–93
def EliminationOverClosureFromInputs : Prop := ReduceToLevelZero → IdealPowerDescent → HomogeneousLiftFromLevelZero → EliminationOverAlgebraicClosure

-- Project 11 · P.M04806 · line 9 · adapted
private theorem coordinate_card (r n : ℕ) : Fintype.card (WittCoordIdx (constantDepth r n)) = r * n := by
  let e : WittCoordIdx (constantDepth r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

-- Project 11 · P.M04806 · line 17 · adapted
private theorem natWeight_eq_normalized (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    (weight (fun v : WittCoordIdx (constantDepth r (m + 1)) => p ^ v.1.2) a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, coordWeight, Pi.one_apply, one_mul, constantDepth]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

-- Project 11 · P.M04806 · line 26 · adapted
theorem eliminate_over_algebraic_closure : EliminationOverClosureFromInputs := by
  intro hReduce hDescent low p _ K _ _ _ r m N Q γ hN hp hQ hγ hγN
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hPrime : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold certificateDegreeBound
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hQweight : Q ∈ weightAtMost p _ K 1 (N : ℕ) := mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hγ a ha).le.trans hγN
  obtain ⟨ρ, R, hρ, hRne, hRs, hRpower, hRweight⟩ :=
    hReduce p K r m Q N 1 (N + 1) hQ hQweight Nat.one_pos hN (by rw [mul_one]) hPrime
  set w : WittCoordIdx (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have hRnatWeight : assemblyWeightBound w R (c * ρ) := by
    intro a ha
    have h1 := mem_weightAtMost_iff.1 hRweight a ha
    have h2 := natWeight_eq_normalized p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, hGne, hGsupport, hGideal, hGnatWeight⟩ := hDescent p (WittCoordIdx (constantDepth r (m + 1))) K w _ _ R ρ c hρ hRne hRs hRpower hRnatWeight
  have hGweight : ∀ a ∈ G.support, indexWeight p 1 a ≤ certificateDegreeBound r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (WittCoordIdx (constantDepth r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (hGnatWeight a ha)
    rw [natWeight_eq_normalized p a, coordinate_card, hc] at h1
    unfold certificateDegreeBound
    push_cast at h1 ⊢
    have h2 : indexWeight p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hGne
  set G' := weightComponent p _ K (indexWeight p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if indexWeight p 1 a = indexWeight p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', weightComponent, coeff_weightedHomogeneousComponent]
    rfl
  have hGprimeNe : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have hGprimeWeight : G' ∈ exactWeight p _ K 1 (indexWeight p 1 a₀) := by
    refine mem_exactWeight_iff.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have hGprimeSupport : G' ∈ MvPolynomial.supported K {v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at hGsupport ⊢
    intro v hv
    obtain ⟨d, hd, hvd⟩ := (mem_vars_iff_mem_support v).1 hv
    exact hGsupport ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, hvd⟩)
  have hGprimeIdeal : G' ∈ derivativeIdeal p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := component_mem_span (δ := indexWeight p 1 a₀) hγ hGideal 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (derivativeIdeal p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (derivative_mem hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, hLift⟩ := low p K r m G' (indexWeight p 1 a₀) hGprimeNe hGprimeSupport hGprimeWeight
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (hGweight a₀ ha₀)
  · rw [hLift]
    refine derivativeIdeal_mono ?_ Q (derivative_mem_derivativeIdeal hGprimeIdeal I)
    push_cast
    linarith

end RationalAbcReading.Elimination
