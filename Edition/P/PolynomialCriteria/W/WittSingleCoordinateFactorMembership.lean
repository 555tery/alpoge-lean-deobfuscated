/- Reading edition
Constructs a homomorphism retaining one Witt coordinate family and combines coordinate
substitution with weight bounds to derive factor membership modulo the relation space.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithmeticCore.AbcCriteria
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace SingleCoordinateSubstitution

variable {K : Type} [Field K] {m : ℕ}

def replaceCoordinate {m : ℕ} (v : Fin 3) (w : CoordIndex (constantDepth 2 (m + 1))) : CoordIndex fun _ : Fin 3 => m + 1 :=
  ⟨(v, w.1.2), w.2⟩

def substitution (m : ℕ) (j : Fin 2) (v : Fin 3) : CoordPolynomial K (constantDepth 2 (m +
    1)) →ₐ[K] CoordPolynomial K fun _ : Fin 3 => m + 1 :=
  aeval fun w => if w.1.1 = j then X (replaceCoordinate v w) else 0

theorem ev_single_eq {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (j : Fin 2) (v : Fin 3) (y :
    CoordinateFamily p (Fin 3) S)
    (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (Pi.single j (y v) : CoordinateFamily p (Fin 2) S) Q =
      ev K (fun _ : Fin 3 => m + 1) y (substitution m j v Q) := by
  have h : (ev K (constantDepth 2 (m + 1)) (Pi.single j (y v) : CoordinateFamily p (Fin 2) S)) =
      (ev K (fun _ : Fin 3 => m + 1) y).comp (substitution m j v) := by
    refine algHom_ext fun w => ?_
    rw [AlgHom.comp_apply, ev_X, substitution, aeval_X, Pi.single_apply]
    by_cases hw : w.1.1 = j
    · simp only [hw, ↓reduceIte, ev_X]
      rfl
    · simp only [hw, ↓reduceIte, map_zero, WittVector.zero_coeff]
  exact DFunLike.congr_fun h Q

theorem substitution_monomial (p : ℕ) [Fact p.Prime] (j : Fin 2) (v : Fin 3) (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    substitution (K := K) m j v (monomial I 1) ∈ exactWeight p (fun _ : Fin 3 => m + 1) K 1 (indexWeight p 1 I) := by
  classical
  induction I using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, show indexWeight p 1 (0 : WittMultiIndex (constantDepth 2 (m + 1))) = 0 from map_zero _]
    simpa using weightedHomog_pow_mem (p := p) (ω := (1 : Fin 3 → ℝ)) (γ := 0) (Q := (0 : CoordPolynomial K fun _ : Fin 3 => m + 1))
      (zero_mem _) 0
  | single_add w n I _ hn ih =>
    rw [monomial_single_add, map_mul, map_pow, multiIndexWeight_add, SevenSlotEmbedding.multiIndexWeight_single]
    refine weightedHomog_mul_mem ?_ ih
    rw [substitution, aeval_X]
    split_ifs with hw
    · have h := SevenSlotEmbedding.X_pow_mem_weightedHomog (p := p) (K := K) (ω := (1 : Fin 3 → ℝ))
        (replaceCoordinate v w) n
      have hCoordWeight : coordWeight p (replaceCoordinate v w) = coordWeight p w := rfl
      simpa [hCoordWeight] using h
    · rw [zero_pow hn]
      exact zero_mem _

end SingleCoordinateSubstitution
open SingleCoordinateSubstitution

theorem factor_membership_step : FactorMembershipStep := by
  classical
  intro growthLabelVertex hWeight p _ K _ r m N G k v e g P hk hP hv hg
  obtain ⟨ψ, hPsiX, hPsiDegree, hPolyAux⟩ := growthLabelVertex p K r m v e
  obtain ⟨hDegreeOne, hDegreeAux⟩ := hWeight p K r m
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have he : ((((e : ℕ) + 1 : ℕ) : ℝ) + 1) ≤ r + 1 := by
    have := e.isLt
    exact_mod_cast (by omega : (e : ℕ) + 1 + 1 ≤ r + 1)
  have hkLarge : ((r : ℝ) + 2) ^ 3 * (N + 1) ≤ k := by exact_mod_cast hk
  have hNLeK : (N : ℝ) ≤ k := by
    have h : N ≤ k := le_trans (le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ (by positivity))) hk
    exact_mod_cast h
  have hbound : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) + ((r : ℝ) ^ 2 + 1) * 1 ≤ k := by
    have h1 : ((r : ℝ) ^ 2 + 1) * (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) ≤ ((r : ℝ) ^ 2 + 1) * ((r + 1) * N) := by
      gcongr
    nlinarith [mul_nonneg hr hN, mul_nonneg (mul_nonneg hr hr) hN, mul_nonneg (mul_nonneg hr hr) hr]
  have mono : ∀ {Q : CoordPolynomial K fun _ : PointIndex r => m + 1} {γ γ' : ℝ}, Q ∈ weightAtMost p _ K 1 γ → γ ≤ γ' →
      Q ∈ weightAtMost p _ K 1 γ' := fun h hγ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ
  have hI0 : ∀ I : WittMultiIndex (constantDepth 2 (m + 1)), 0 ≤ indexWeight p 1 I := fun I => indexWeight_nonneg (fun _ => zero_le_one) I
  rw [hPolyAux P, ev_add_taylor _ _ P (subset_refl _)]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [← ev_map_eq ψ, ev_single_eq (![0, 1, 0] v) v (evaluatedWittTriple p K r m)]
  have hDMem : D p K I P ∈ weightAtMost p _ K 1 N :=
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hP) a ha).trans (by linarith [hI0 I])
  have hDegreeBound := hDegreeOne v ((e : ℕ) + 1) N (D p K I P) hN hDMem
  have hMonomial := substitution_monomial (K := K) p (![0, 1, 0] v) v I
  by_cases h1 : 1 ≤ indexWeight p 1 I
  · by_cases hIN : indexWeight p 1 I ≤ N
    · have hEvMem : ev K _ (evaluatedWittTriple p K r m) (substitution m (![0, 1, 0] v) v (monomial I 1)) ∈
          relationSpace p K (m + 1) k (evaluatedWittTriple p K r m) := by
        refine Submodule.mem_map_of_mem (f := (ev K _ (evaluatedWittTriple p K r m)).toLinearMap) ⟨?_, ?_⟩
        · exact mem_weightedDegGeOne.2 fun a ha => (mem_exactWeight_iff.1 hMonomial a ha).symm ▸ h1
        · refine mem_weightAtMost_iff.2 fun a ha => ?_
          rw [mem_exactWeight_iff.1 hMonomial a ha]
          linarith
      rw [mul_comm (ψ _) _]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hEvMem)
        (mono (hPsiDegree _ _ (by positivity) hDegreeBound) (by nlinarith))
    · have hz : D p K I P = 0 := by
        by_contra hNonzero
        obtain ⟨a, ha⟩ := support_nonempty.2 hNonzero
        have h2 := mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hP) a ha
        linarith [hI0 a]
      rw [hz, map_zero, map_zero, zero_mul]
      exact zero_mem _
  · replace h1 := not_le.1 h1
    have hM : ∀ a ∈ (ev K _ (localJetTuple p K m v ((e : ℕ) + 1)) (D p K I P)).support, p ^ m * G ≤ a (parameterCoord m) := by
      intro a ha
      have h2 : g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * indexWeight p 1 I ≤ (a (parameterCoord m) : ℝ) / (p : ℝ) ^ m :=
        mem_vanishingConditions_iff.1 hv I ha
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : (G : ℝ) ≤ g - ((((e : ℕ) + 1 : ℕ) : ℝ) + m + 1) * indexWeight p 1 I := by
        push_cast at hg ⊢
        nlinarith [hI0 I]
      have h4 : ((p ^ m * G : ℕ) : ℝ) ≤ a (parameterCoord m) := by
        push_cast
        nlinarith [pow_pos hp m]
      exact_mod_cast h4
    obtain ⟨R, hR⟩ := SevenSlotEmbedding.exists_X_pow_mul_of_support_le hM
    have hRMem : R ∈ weightAtMost p _ K 1 (((((e : ℕ) + 1 : ℕ) : ℝ) + 1) * N) := by
      refine mem_weightAtMost_iff.2 fun b hb => ?_
      have hs : Finsupp.single (parameterCoord m) (p ^ m * G) + b ∈ (ev K _ (localJetTuple p K m v ((e :
          ℕ) + 1)) (D p K I P)).support := by
        rw [hR, mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hb
      have h5 := mem_weightAtMost_iff.1 hDegreeBound _ hs
      rw [multiIndexWeight_add] at h5
      linarith [indexWeight_nonneg (p := p) (dep := constantDepth 3 (m + 1)) (ω := 1) (fun _ => zero_le_one)
        (Finsupp.single (parameterCoord m) (p ^ m * G))]
    have hEvMem2 : ev K _ (evaluatedWittTriple p K r m) (substitution m (![0, 1, 0] v) v (monomial I 1)) ∈
        weightAtMost p _ K 1 (((r : ℝ) ^ 2 + 1) * 1) :=
      hDegreeAux 1 _ zero_le_one (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hMonomial a ha).le.trans h1.le)
    have hU : wittFrobeniusSubstitution p (fun _ : PointIndex r => m + 1) K (X (.inr (.inr (v, e)))) ^ G =
        X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ^ (p ^ m * G) := by
      rw [pow_mul, wittFrobeniusSubstitution, aeval_X]
      simp [wittVariables, WittVector.coeff_mk]
    rw [hR, map_mul, map_pow, hPsiX, ← hU, mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (mono (mul_mem_weightAtMost (hPsiDegree _ R (by positivity) hRMem) hEvMem2) hbound)

end ArithmeticCore.AbcCriteria
