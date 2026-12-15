import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights

/-!
# Factorization and bounded-weight membership for Witt-coordinate polynomials

The coordinate substitution writes the evaluation as a sum of Taylor terms.
At weight at least one, the relation itself supplies the required factor.
Below weight one, the order of vanishing supplies a high power of the chosen
parameter. The estimate on k leaves room for all remaining factors.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

section Homogeneous
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 122–125
omit [Fact p.Prime] in
theorem weight_of_one {a : WittMultiIndex dep} (ha : a ∈ (1 : WittCoordinatePolynomial K dep).support) : indexWeight p ω a = 0 := by
  rw [← C_1] at ha
  rw [Monomial.index_of_mem_C ha, Auxiliary.indexWeight_zero]

-- Project 11 · P.M28137 · lines 143–150
theorem exactWeight_pow (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) : Q ^ k ∈ exactWeight p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_exactWeight_iff.2 fun a ha => weight_of_one ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact exactWeight_mul ih h

-- Project 11 · P.M81211 · lines 59–63
omit [Fact p.Prime] in
theorem X_pow_exactWeight (v : WittCoordIdx dep) (k : ℕ) :
    (X v ^ k : WittCoordinatePolynomial K dep) ∈
      exactWeight p dep K ω (k * (ω v.1.1 * coordWeight p v)) := by
  classical
  rw [mem_exactWeight_iff, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), Auxiliary.indexWeight_single]

end Homogeneous

-- Project 11 · P.M12917 · lines 11–59
namespace SingleCoordinate

variable {K : Type} [Field K] {m : ℕ}

-- Retargets a two-variable Witt coordinate index to a chosen slot among the three
-- relation variables while preserving its Witt level.
def retargetCoord {m : ℕ} (v : Fin 3) (w : WittCoordIdx (constantDepth 2 (m + 1))) : WittCoordIdx fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

-- Defines the algebra homomorphism sending coordinates of the chosen input variable
-- to the target relation slot and zeroing the other variable.
def singleCoordHom (m : ℕ) (j : Fin 2) (v : Fin 3) :
    WittCoordinatePolynomial K (constantDepth 2 (m + 1)) →ₐ[K]
      WittCoordinatePolynomial K (fun _ : Fin 3 => m + 1) :=
  aeval fun w => if w.1.1 = j then X (retargetCoord v w) else 0

-- Evaluating a two-variable polynomial at a single-coordinate Witt vector agrees
-- with evaluating its retargeted image at the full three-variable tuple.
theorem evalWitt_single {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2)
    (v : Fin 3) (y : WittFamily p (Fin 3) S)
    (Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1))) :
    evalWitt K (constantDepth 2 (m + 1)) (Pi.single j (y v) : WittFamily p (Fin 2) S) Q =
      evalWitt K (fun _ : Fin 3 => m + 1) y (singleCoordHom m j v Q) := by
  have h : (evalWitt K (constantDepth 2 (m + 1)) (Pi.single j (y v) : WittFamily p (Fin 2) S)) =
      (evalWitt K (fun _ : Fin 3 => m + 1) y).comp (singleCoordHom m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, evalWitt_X, singleCoordHom, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, evalWitt_X]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

-- Shows by induction on the exponent multi-index that retargeting a monomial
-- preserves weighted homogeneity and total weight.
theorem retarget_monomial_exactWeight (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3)
    (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    singleCoordHom (K := K) m j v (monomial I 1) ∈ exactWeight p (fun _ : Fin 3 => m + 1) K 1 (indexWeight p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show indexWeight p 1 (0 : WittMultiIndex (constantDepth 2 (m + 1))) = 0 from map_zero _]
    simpa using exactWeight_pow (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0)
        (Q := (0 : WittCoordinatePolynomial K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, indexWeight_add, Auxiliary.indexWeight_single]
    refine exactWeight_mul ?_ ih
    rw [singleCoordHom, aeval_X]
    split_ifs with hw
    · have h := X_pow_exactWeight (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (retargetCoord v w) n
      have hcoord_weight : coordWeight p (retargetCoord v w) = coordWeight p w := rfl
      simpa [hcoord_weight] using h
    · rw [zero_pow hn]
      exact zero_mem _

end SingleCoordinate
open SingleCoordinate


-- Project 11 · P.M12917 · lines 62–148
-- Proves that a bounded-weight polynomial with sufficient vanishing order lies in
-- the product of the lifted factor-plus-relations submodule and the degree-k weight
-- space.
theorem factor_membership : FactorMembershipReduction := by
  classical
  intro hparam_sub hev_bounds p _ K _ r m N G k v e g P hk hP hvanish hg
  obtain ⟨ψ, hpsi_param, hpsi_weight, hembed_decomp⟩ := hparam_sub p K r m v e
  obtain ⟨hjet_weight, hrel_weight⟩ := hev_bounds p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have hk_real : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have hN_le_k : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  -- Establishes the arithmetic budget showing that the weighted degrees of the jet
  -- derivative and the perturbation fit inside k.
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) +
      ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) *
        ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1} {γ γ' : ℝ}, Q ∈ weightAtMost p _ K 1 γ → γ ≤ γ' →
      Q ∈ weightAtMost p _ K 1 γ' := fun h hγ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ
  have hI0 : ∀ I : WittMultiIndex (constantDepth 2 (m + 1)), 0 ≤ indexWeight p 1 I := fun I => indexWeight_nonneg
      (fun _ => zero_le_one) I
  -- Rewrites the embedded polynomial via the local substitution decomposition and
  -- expands the perturbation using the Witt-vector Taylor formula.
  rw [hembed_decomp P, evalWitt_add _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← map_evalWitt ψ, evalWitt_single (![0, 1, 0] v) v (wittRelations p K r m)]
  have hderiv_mem : wittDerivative p K I P ∈ weightAtMost p _ K 1 N :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (derivative_weightAtMost I hP) a ha).trans (by linarith [hI0 I])
  have hjet_deriv_mem := hjet_weight v ((e : ℕ) + 1) N (wittDerivative p K I P) hN hderiv_mem
  have hmon_homog := retarget_monomial_exactWeight (K := K) p (![0, 1, 0] v) v I
  -- Splits each Taylor term according to whether the multi-index weight is at least 1
  -- or strictly less than 1.
  by_cases h1 : 1 ≤ indexWeight p 1 I
  · by_cases hIN : indexWeight p 1 I ≤ N
    · have hrel_ideal_mem : evalWitt K _ (wittRelations p K r m) (singleCoordHom m (![0, 1, 0] v) v (monomial I 1)) ∈
          relationSpace p K (m + 1) k (wittRelations p K r m) := by
        refine Submodule.mem_map_of_mem (f := (evalWitt K _ (wittRelations p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hmon_homog a ha).symm ▸ h1
        · refine mem_weightAtMost_iff.2 fun a ha => ?_
          rw [mem_exactWeight_iff.1 hmon_homog a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hrel_ideal_mem)
        (mono (hpsi_weight _ _ (by positivity) hjet_deriv_mem) (by nlinarith))
    -- When the Taylor index weight exceeds N, the derivative vanishes identically
    -- because every remaining monomial would have negative weight.
    · have hz : wittDerivative p K I P = 0 := by
        by_contra hderiv_ne
        obtain ⟨a, ha⟩ := support_nonempty.2 hderiv_ne
        have h2 := mem_weightAtMost_iff.1 (derivative_weightAtMost I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    -- When the Taylor index weight is less than 1, the vanishing order bound forces
    -- every monomial in the evaluated derivative to be divisible by the parameter raised
    -- to p^m G.
    have hM : ∀ a ∈ (evalWitt K _ (vanishingPoint p K m v ((e : ℕ) + 1)) (wittDerivative p K I P)).support,
        p ^ m * G ≤ a (vanishingCoord m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * indexWeight p 1 I ≤ (a (vanishingCoord m) : ℝ) / (p : ℝ) ^ m :=
        mem_vanishingConditions_iff.1 hvanish I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * indexWeight p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (vanishingCoord m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    -- Factors out this parameter power, bounds the weighted degree of the quotient and
    -- the relation factor, and maps the parameter power to the lifted G-th factor power
    -- via psi.
    obtain ⟨R, hR⟩ := Reindex.pow_dvd_of_support hM
    have hquot_mem : R ∈ weightAtMost p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_weightAtMost_iff.2 fun b hb => ?_
      have hs : Finsupp.single (vanishingCoord m) (p ^ m * G) + b ∈
          (evalWitt K _ (vanishingPoint p K m v ((e : ℕ) + 1)) (wittDerivative p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_weightAtMost_iff.1 hjet_deriv_mem _ hs
      rw [indexWeight_add] at h5
      linarith [indexWeight_nonneg (p := p) (dep := constantDepth 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (vanishingCoord m) (p ^ m * G))]
    have hmon_ev_mem : evalWitt K _ (wittRelations p K r m) (singleCoordHom m (![0, 1, 0] v) v (monomial I 1)) ∈
        weightAtMost p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      hrel_weight 1 _ zero_le_one (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hmon_homog a ha).le.trans h1.le)
    have hU : liftForm p (fun _ : VariableIndex r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, liftForm, aeval_X]
      simp [wittVariables, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, hpsi_param, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mul_mem_weightAtMost (hpsi_weight _ R (by positivity) hquot_mem) hmon_ev_mem) hbound)

end RationalAbcReading.Membership
