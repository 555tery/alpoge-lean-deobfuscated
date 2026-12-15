/- Reading edition
Uses a clearing hypothesis to write a Frobenius lift of a bounded nonzero polynomial as a
combination of bounded derivatives, with degree bounds controlled by iterated growth
functions.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.A.AffineDehomogenizationElimination
public import P.Arithmetic.T.TruncatedTaylorOperatorSpec
public import P.Arithmetic.D.DerivativeIdealLowDegreeProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
namespace derivativeIdealLiftStep
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.WittConstruction ArithmeticCore.V.WittConstruction.TruncCongr ArithmeticCore.V.WittConstruction.Affine
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex)
open ArithmeticCore.UniformSelection.IsSplitGadget (BoundedFrobeniusLiftInDerivativeIdeal)
open ArithmeticCore.UniformSelection.ExplicitInequalities2 (iteratedSquareBound derivative_ideal_existence)

theorem frobenius_lift_in_derivative_ideal {s n k κ : ℕ} (clear : HomogeneousClearing) (hn : 0 < n)
    (hκ : BoundedFrobeniusLiftInDerivativeIdeal ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : JetCoeffIndex K n (Fin s)) (hQNonneg : Q ≠ 0) (hQCondition : Q ∈ weightAtMost p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → WittMultiIndex fun _ : Fin s => n) (A : Fin m → JetCoeffIndex K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ wittFrobeniusSubstitution p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, indexWeight p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ weightAtMost p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, hQsDeg, hClosed4⟩ := clear p K (Fin s) n k Q hn hQCondition
  have hEvalQs : ev K _ (affineChart p K s n) Qs = Q := by
    have h1 := hClosed4 (JetCoeffIndex K n (Fin s)) 1 (wittVariables p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_witt_variables] at h1
    exact h1
  have hQsNeZero : Qs ≠ 0 := fun h => hQNonneg (by rw [← hEvalQs, h, map_zero])
  obtain ⟨h, δ, hhSpec, hhom, hhBound, hhEval⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeZero hQsDeg le_rfl
  have hHomFamilyBound := mem_span_derivative_products hQsDeg (homogeneous_lift_exactWeight (fun _ => hn) hhom) hhEval
  obtain ⟨T, hT⟩ : ∃ T : Set (JetCoeffIndex K n (Fin s)), T = {x | ∃ J : WittMultiIndex fun _ : Fin s => n,
      indexWeight p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : WittMultiIndex fun _ : Option (Fin s) => n, indexWeight p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ weightAtMost p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (affineChart p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : indexWeight p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := weight_le_of_indexWeight_le (p := p) hn hI'
    obtain ⟨t, c, htProp, hc⟩ := affine_coeff_weight_bound (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hClosed4 I (by push_cast at hw ⊢; linarith)
    rw [map_mul, htProp, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hCoeffZero31 : c J = 0
    · rw [hCoeffZero31, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hCoeffZero31
    have hA' : A ∈ weightAtMost p _ K 1 (κ : ℝ) := mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hA a ha).trans (by exact_mod_cast hhBound)
    have h1 : c J ∈ weightAtMost p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := coeff_mem_weightAtMost hn hcF (hJI.trans hw)
    have h2 := mul_mem_weightAtMost h1 (ev_affineChart_mem_weightAtMost hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (indexWeight_le_of_weight_le hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (affineChart p K s n) A, mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (affineChart p K s n) (wittFrobeniusSubstitution p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (affineChart p K s n)).toLinearMap)).2 ?_ hHomFamilyBound
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_affineChart_frobeniusLift hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : WittMultiIndex fun _ : Fin s => n, indexWeight p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ weightAtMost p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : JetCoeffIndex K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hIndexJ A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, dehomogenize7 K s h, dehomogenize_ne_zero hhom hhSpec,
    (totalDegree_dehomogenize_le hhom).trans (hhBound.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hIndexJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem sq_add_two_le_apply5 (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem self_le_iterate6 (hG : Good G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := sq_add_two_le_apply5 hG (G^[d] b)
    nlinarith

theorem iterate_le_iterate_of_le25 (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact self_le_iterate6 hG d _

theorem nested_max_bound_le_iterate (hG : Good G) (S N : ℕ) : iteratedSquareBound S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := sq_add_two_le_apply5 hG N
      nlinarith
    show max N (iteratedSquareBound S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((self_le_iterate6 hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem lift_degree_le_jump (hG : Good G) (s n k : ℕ) :
    iteratedSquareBound ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ jump2 G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have hCoeffBound2 := sq_add_two_le_apply5 hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : iteratedSquareBound S (n * k) ≤ G^[S + 2] b := by
    refine (nested_max_bound_le_iterate hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact iterate_le_iterate_of_le25 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := sq_add_two_le_apply5 hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := iterate_le_iterate_of_le25 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : iteratedSquareBound S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := sq_add_two_le_apply5 hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have hSBound : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (iterate_le_iterate_of_le25 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (iterate_le_iterate_of_le25 hG hSBound b)

end derivativeIdealLiftStep

open derivativeIdealLiftStep in
theorem witt_elimination_of_clearing : derivativeIdealLiftStep := by
  intro clear G G' hIndexJ s n k hn
  refine ⟨ArithmeticCore.UniformSelection.ExplicitInequalities2.iteratedSquareBound ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (lift_degree_le_jump hIndexJ.1 s n k).trans (hIndexJ.2 _), ?_⟩
  intro p _ hp K _ _ _ Q hQNonneg hQCondition
  exact frobenius_lift_in_derivative_ideal clear hn (fun p _ hp' => ArithmeticCore.UniformSelection.ExplicitInequalities2.derivative_ideal_existence _ _ p hp') p hp K Q hQNonneg hQCondition

end ArithmeticCore.V.Vojta.TransferCertificate
