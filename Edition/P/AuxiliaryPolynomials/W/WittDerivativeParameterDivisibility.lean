/- Reading edition
Constructs a parameter-preserving substitution using truncated Witt vectors to transfer
divisibility from polynomial evaluations to suitably scaled derivative evaluations.
-/

import P.AuxiliaryPolynomials.W.WittEvaluationWeightFiltration
import P.CoordinateModels.W.WittAdditionPullbackVariables

open MvPolynomial
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem pow_mem_iterate_verschiebung [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hVerschiebung : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← hVerschiebung, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem truncate_iterate_verschiebung_mul (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem truncate_teichmuller_pow_factor [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := pow_mem_iterate_verschiebung hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, truncate_iterate_verschiebung_mul, add_zero, mul_comm c]

private theorem truncate_map_eq_of_truncate_eq {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, AdditionPullback.truncate_eq_iff_coeff.1 h j hj]

end Witt

section InfiniteDepthScaling
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem eval_teichmuller_scaled_monomial {ι : Type} {dep : ι → ℕ} (a : S) (J : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * wittVariables p dep S l) (monomial J 1) =
      monomial J (a ^ SectorVanishing.wt p J) := by
  have h : ∀ v : CoordIndex dep, (WittVector.teichmuller p (C a) * wittVariables p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [WittAuxiliary.teichmuller_mul_coeff2, AdditionPullback.witt_variable_coeff_of_lt]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, SectorVanishing.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem arithmetic_action_mul_scalar {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    WittAuxiliary.act2 B (fun i => t * z i) = fun i => t * WittAuxiliary.act2 B z i :=
  Matrix.mulVec_smul _ t z

end InfiniteDepthScaling

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev ParameterPolynomial (K : Type) [Field K] (m : ℕ) : Type := CoordPolynomial K (constantDepth 3 (m + 1))

private abbrev PerturbationPolynomial (K : Type) [Field K] (m : ℕ) : Type :=
  CoordPolynomial (ParameterPolynomial K m) (constantDepth 2 (m + 1))

private theorem exists_parameter_perturbation (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : ParameterPolynomial K m →ₐ[K] PerturbationPolynomial K m,
      φ (X (parameterCoord m)) = C (X (parameterCoord m)) ∧ ∀ Q : CoordPolynomial K (constantDepth 2 (m + 1)),
        φ (ev K _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) Q) =
          ev K _ (CoordinateFamily.map (IsScalarTower.toAlgHom K (ParameterPolynomial K m) (PerturbationPolynomial K m) : _ →+* _)
                (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) +
            fun l => WittVector.teichmuller p (C (X (parameterCoord m) ^ (e + m)) : PerturbationPolynomial K m) *
              wittVariables p (constantDepth 2 (m + 1)) (ParameterPolynomial K m) l) Q := by
  obtain ⟨c, hc⟩ := truncate_teichmuller_pow_factor (wittVariables p (constantDepth 3 (m + 1)) K 1) e m
  have hu : (wittVariables p (constantDepth 3 (m + 1)) K 1).coeff 0 = X (parameterCoord m) :=
      AdditionPullback.witt_variable_coeff_of_lt (parameterCoord m)
  rw [hu] at hc
  set incl : ParameterPolynomial K m →+* PerturbationPolynomial K m :=
    ↑(IsScalarTower.toAlgHom K (ParameterPolynomial K m) (PerturbationPolynomial K m)) with hincl
  set ε := wittVariables p (constantDepth 2 (m + 1)) (ParameterPolynomial K m)
  set t := WittVector.teichmuller p (C (X (parameterCoord m) ^ (e + m)) : PerturbationPolynomial K m) with ht
  have hTruncEq : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (wittVariables p _ K 1) ^ e * WittVector.map incl c) := by
    have h := truncate_map_eq_of_truncate_eq incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : CoordinateFamily p (Fin 3) (PerturbationPolynomial K m) :=
    ![WittVector.map incl (wittVariables p _ K 0) + t * WittAuxiliary.act2 B ε 1,
      WittVector.map incl (wittVariables p _ K 1),
      WittVector.map incl (wittVariables p _ K 2) + WittVector.map incl c * WittAuxiliary.act2 B ε 0] with hz
  have hTruncate2 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (constantDepth 3 (m + 1)) z : ParameterPolynomial K m →+* _) (wittVariables p _ K l)) =
        WittVector.truncate (m + 1) (z l) := truncate_map_ev_genericWitt z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [ev_X]
    simp [parameterCoord, hz, WittVector.map_coeff, hu, hincl]
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [CoordinateFamily.map, Pi.add_apply, constantDepth]
  have hshift : t * ε l = WittAuxiliary.act2 B' (fun i => t * WittAuxiliary.act2 B ε i) l := by
    rw [arithmetic_action_mul_scalar, WittAuxiliary.arithmeticAction_comp_apply, hB, WittAuxiliary.arithmeticAction_one_apply]
  rw [WittAuxiliary.map_arithmeticAction, WittAuxiliary.map_arithmeticAction, hshift,
      ← congrFun (WittAuxiliary.arithmeticAction_add_apply B' _ _) l]
  refine WittAuxiliary.truncate_arithmeticAction_congr B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, wittSubstFamily, Matrix.cons_val_zero, map_mul, map_pow, map_add, hTruncate2,
      hTruncEq]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, wittSubstFamily, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hTruncate2, hz]
    rfl

end Subst

theorem derivativeDivisibilityLoss : derivativeDivisibility := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, hPhiSpec, hφ⟩ := exists_parameter_perturbation (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, hPhiSpec, hφ P, ev_add_taylor _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← ev_map_eq, eval_teichmuller_scaled_monomial, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← slot_degree_add_eq_weight, ← pow_mul, mul_comm] at h
  · rw [diff_eq_coeff_addition_pullback, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end ArithmeticCore.AuxiliaryPolynomials
