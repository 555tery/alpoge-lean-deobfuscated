/- Reading edition
Uses truncated Witt vector identities to construct a substitution realizing translation by
scaled Witt variables and transfer parameter divisibility to scaled derivative
evaluations.
-/

import P.AuxiliaryPolynomials.W.WittPolynomialCertificateChainPart2
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import Q.AdditionalResults.E.EvaluationNaturality

open MvPolynomial
noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem pow_eq_verschiebung_iterate [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_verschiebung_mul [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem truncate_teichmuller_pow_factor [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_eq_verschiebung_iterate hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_verschiebung_mul, add_zero, mul_comm c]

private theorem truncate_map_eq_of_truncate_eq {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, AdditionPullback.truncate_eq_iff_coeff.1 h j hj]

end Witt

section InfiniteDepthScaling
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem ev_teichmuller_monomial2 {ι : Type} {dep : ι → ℕ} (a : S) (J : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * wittVariables p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : CoordIndex dep, (WittVector.teichmuller p (C a) * wittVariables p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittAuxiliary.teichmuller_mul_coeff2, AdditionPullback.witt_variable_coeff_of_lt]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem arithmeticAction_mul_left {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : WittAuxiliary.act2 B (fun i => t * z i) = fun i => t * WittAuxiliary.act2 B z i := by
  funext i
  simp only [WittAuxiliary.act2, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end InfiniteDepthScaling

private theorem weighted_sum_eq_sum_slotDegrees (p m : ℕ) (J : WittMultiIndex (constantDepth 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = slotDegree p J 0 + slotDegree p J 1 := by
  rw [slotDegree, slotDegree, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem exists_substitution_hom (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] CoordPolynomial (CoordPolynomial K (constantDepth 3 (m +
        1))) (constantDepth 2 (m + 1)),
      φ (X (parameterCoord m)) = C (X (parameterCoord m)) ∧ ∀ Q : CoordPolynomial K (constantDepth 2 (m + 1)),
        φ (ev K _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) Q) =
          ev K _ (CoordinateFamily.map (IsScalarTower.toAlgHom K (CoordPolynomial K (constantDepth 3 (m + 1)))
              (CoordPolynomial (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) :
                  _ →+* _) (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (parameterCoord m) ^ (e + m)) : CoordPolynomial (CoordPolynomial K (constantDepth 3 (m +
                    1))) (constantDepth 2 (m + 1))) *
              wittVariables p (constantDepth 2 (m + 1)) (CoordPolynomial K (constantDepth 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := truncate_teichmuller_pow_factor (wittVariables p (constantDepth 3 (m + 1)) K 1) e m
  have hu : (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff 0 = X (parameterCoord m) :=
      AdditionPullback.witt_variable_coeff_of_lt (parameterCoord m)
  rw [hu] at hc
  set combinedOffset := IsScalarTower.toAlgHom K (CoordPolynomial K (constantDepth 3 (m + 1))) (CoordPolynomial
      (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1)))
    with hMemA
  set ε := wittVariables p (constantDepth 2 (m + 1)) (CoordPolynomial K (constantDepth 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (parameterCoord m) ^ (e + m)) : CoordPolynomial (CoordPolynomial K
      (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m +
          1)) →+* CoordPolynomial (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1)))
          (wittVariables p _ K 1) ^ e *
        WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial
            (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) c) := by
    have h := truncate_map_eq_of_truncate_eq (combinedOffset : CoordPolynomial K (constantDepth 3 (m +
        1)) →+* CoordPolynomial (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hMemA, algebraMap_eq]
  set z : CoordinateFamily p (Fin 3) (CoordPolynomial (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) :=
    ![WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial
        (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) (wittVariables p _ K 0) + t *
        WittAuxiliary.act2 B ε 1,
      WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial
          (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) (wittVariables p _ K 1),
      WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial
          (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) (wittVariables p _ K 2) +
          WittVector.map (combinedOffset : CoordPolynomial K (constantDepth 3 (m + 1)) →+* CoordPolynomial
          (CoordPolynomial K (constantDepth 3 (m + 1))) (constantDepth 2 (m + 1))) c * WittAuxiliary.act2 B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (constantDepth 3 (m + 1)) z : CoordPolynomial K (constantDepth 3 (m + 1)) →+* _) (wittVariables p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_map_ev_genericWitt z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_X]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, hMemA]
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e) l) + t * ε l)
  have hη : t * ε l = WittAuxiliary.act2 B' (fun i => t * WittAuxiliary.act2 B ε i) l := by
    rw [arithmeticAction_mul_left, WittAuxiliary.arithmeticAction_comp_apply, hB, WittAuxiliary.arithmeticAction_one_apply]
  rw [WittAuxiliary.map_arithmeticAction, WittAuxiliary.map_arithmeticAction, hη,
      ← congrFun (WittAuxiliary.arithmeticAction_add_apply B' _ _) l]
  refine WittAuxiliary.truncate_arithmeticAction_congr B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (wittVariables p _ K 1 ^ e * wittVariables p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (wittVariables p _ K 1 ^ e * wittVariables p _ K 2) + t * WittAuxiliary.act2 B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (wittVariables p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (wittVariables p _ K 0) + t * WittAuxiliary.act2 B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem derivativeDivisibilityLoss : derivativeDivisibility := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hPhiAux3, hφ⟩ := exists_substitution_hom (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, hPhiAux3, hφ P, ev_add_taylor _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← ev_map_eq, ev_teichmuller_monomial2, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [weighted_sum_eq_sum_slotDegrees, ← pow_mul, mul_comm] at h
  · rw [diff_eq_coeff_addition_pullback, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end ArithmeticCore.AuxiliaryPolynomials
