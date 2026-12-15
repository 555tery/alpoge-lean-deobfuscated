/- Reading edition
Combines absolute coefficient sum estimates and injective variable renaming to bound the
number of variables and polynomial sizes in an extended root difference system.
-/

module
public import P.Arithmetic.W.WeightedCopyTangentStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily

open MvPolynomial ArithmeticCore.ReciprocalDifferenceHeights ArithmeticCore.V.Vojta

namespace RootDifferenceSystemSizeBound

theorem coeff_abs_sum_eq_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem sum_nat_abs_coeff_add_le14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [coeff_abs_sum_eq_of_support_subset (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_abs_sum_eq_of_support_subset P (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_sum_eq_of_support_subset Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem sum_nat_abs_coeff_neg2 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem sum_nat_abs_coeff_variable {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem bounded_mono205 {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hsg : s ≤ g) :
    Bounded2 g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem bounded_rename_of_injective32 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem root_var_idx_injective {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (rootVarIdx n T) := by
  intro b c h
  unfold rootVarIdx at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem extended_root_var_total_degree_le {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (extendedRootVar n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [extendedRootVar]
  | succ j => simp [extendedRootVar, totalDegree_X]

theorem extended_root_var_coeff_abs_sum_le {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (extendedRootVar n T a).support, ((extendedRootVar n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [extendedRootVar]
  | succ j => simp only [extendedRootVar, Fin.cases_succ]; rw [sum_nat_abs_coeff_variable]

theorem bounded_root_difference_equation {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    Bounded2 g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + extendedRootVar n T p.2 : MvPolynomial (CoverCoordIdx k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (extended_root_var_total_degree_le n T p.2).trans (by omega)
  · have hFourLeTwoPow : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (sum_nat_abs_coeff_add_le14 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (sum_nat_abs_coeff_add_le14 _ _) _) ?_
    rw [sum_nat_abs_coeff_neg2, sum_nat_abs_coeff_variable, sum_nat_abs_coeff_variable]
    have := extended_root_var_coeff_abs_sum_le n T p.2
    omega

theorem root_difference_variable_card_le (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (CoverCoordIdx k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [CoverCoordIdx, MainCoordIdx, AuxCoordIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end RootDifferenceSystemSizeBound

open RootDifferenceSystemSizeBound in
theorem root_difference_system_size_bound : RootDifferenceSystemSizeBound := by
  intro k n s g T E hE hsg hg
  refine ⟨root_difference_variable_card_le k n T, fun i => ?_⟩
  rcases i with b | p
  · exact bounded_rename_of_injective32 (root_var_idx_injective n T) (bounded_mono205 (hE b.1) hsg)
  · exact bounded_root_difference_equation T p hg

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily
