/- Reading edition
Expresses sections through joint jet constraints, bounds dimension increases under
reduction by local defects, and derives lower bounds for ordinary and adjusted section
degrees.
-/

module

public import P.Auxiliary.G.GraphPreimageDegreeEstimates
public import P.Auxiliary.I.IntegralJetMatricesAndFiltrationDegrees

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SupportReduction
open ArithmeticModel LocalModels SubmoduleModel.Sub

theorem tower_error_le {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    exponent_le_vanishing_bound e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hOneLeH : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hTwoMLeTwoHM : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hLogTwoHLe : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogLe7 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) hTwoMLeTwoHM 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count hLogTwoHLe hLogTwoHNonneg (by positivity)
  have second : sizeLogCost (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (sizeLogCost_mono (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hLogLe7 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (hLogTwoHNonneg.trans hLogTwoHLe)
    rw [sizeLogCost]
    push_cast at h₁ ⊢
    linarith
  rw [exponent_le_vanishing_bound, Real.log_pow, ← mul_assoc]
  linarith

variable {A : ArithmeticModel} {k : ℕ} (E : IntegralSupportData A k)

abbrev jointJetDomain (e : ℕ) : A.M.Sub (Fin e ⊕ JetIndex E.R) := blockSum2 ⊤ (lam E.z E.R)
abbrev jointJetMatrix (e : ℕ) : Matrix (JetIndex E.R) (Fin e ⊕ JetIndex E.R) ℤ := binomialRowFactor (co E.mappedLift E.R e)

theorem eq_comap (e : ℕ) : E.product_le_sections e = (lam E.z E.R).comap2 (intMatrixCast ℚ (co E.mappedLift E.R e)) :=
  sections_eq_iInf_branchSpace E.toData2 E.cast E.one e

theorem reduced_sections_eq_joint_jet_comap {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    E'.product_le_sections e = (A.red P (lam E.z E.R)).comap2 (intMatrixCast _ (co E.mappedLift E.R e)) := by
  rw [sections_eq_iInf_branchSpace E' h.1 E.one, reduce_lam, h.2.2, funext h.2.1]

theorem red_sections_le {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    A.red P (E.product_le_sections e) ≤ E'.product_le_sections e := by
  rw [eq_comap, reduced_sections_eq_joint_jet_comap E h, ← top_inf_eq (comap2 _ (lam E.z E.R))]
  exact (red_inf_comap_le P _ ⊤ _).trans inf_le_right

variable (d : DegreeTheory A)

include d in
theorem dim_sections_jump_le_localDefect {P : Nat.Primes} {E' : Data2 (A.res P).M k} (h : E.IsReduction P E') (e : ℕ) :
    FiniteRankModel.size2 (E'.product_le_sections e) - FiniteRankModel.size2 (E.product_le_sections e) ≤
        A.localDefect P (jointJetMatrix E e) (jointJetDomain E e) := by
  rw [eq_comap, reduced_sections_eq_joint_jet_comap E h]
  exact dim_comap_red_sub_le_localDefect _ d (generated_lam E) P

theorem adjustedDegree_sections_lower_bound (ν : LocalPointData A) {e m : ℕ} (hR : 1 ≤ E.degree2) (he : e ≤ 3 * m) (hm : E.degree2 ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.adjustedD ν (E.z v) - d.adjustedDegree2 ν (commutant_bound_of_pow_sub (jointJetMatrix E e)
        (jointJetDomain E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (jointJetMatrix E e) (jointJetDomain E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.adjustedDegree2 ν (E.product_le_sections e) := by
  have hH := one_le_height_of_totalRadius_pos E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := adjustedDegree_comap_ge (co E.mappedLift E.R e) d ν (generated_lam E) one (co_entries_bounded E e) s hs
  rw [adjustedDegree_lam, Fintype.card_fin, card_jetIndex, ← Data2.degree2, ← eq_comap] at law
  linarith [tower_error_le he hm (hR.trans hm) hH]

theorem adjustedDegree_sections_large_degree (ν : LocalPointData A) {e : ℕ} (he : 2 * E.degree2 ≤ e) :
    ∑ v, -d.adjustedD ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.adjustedDegree2 ν (E.product_le_sections e) := by
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · have empty : IsEmpty (JetIndex E.R) := Fintype.card_eq_zero_iff.1 (by rw [card_jetIndex, ← Data2.degree2, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← sigmaTensor_top, Subsingleton.elim (fun _ : JetIndex E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← adjustedDegree_lam, eq_comap, top, comap_top2, d.adjustedDegree_top, d.adjustedDegree_top, zero_sub, neg_nonpos]
    positivity
  · have law := adjustedDegree_sections_lower_bound E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [commutant_bound_of_pow_sub, cast_graph_matrix, map_graph_matrix_eq_top _ _
        (map_co_top_eq_top E.toData2 E.cast E.one he), d.adjustedDegree_top, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem degree_sections_lower_with_defects (hR : 1 ≤ E.degree2) {e : ℕ} (he : e ≤ 2 * E.degree2 + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localDefect P (jointJetMatrix E e) (jointJetDomain E e) * Real.log P -
      90 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) ≤ d.deg (E.product_le_sections e) := by
  have law := adjustedDegree_sections_lower_bound E d (LocalPointData.triv A) (e :=
      e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.adjustedDegree_triv, d.adjustedD_triv, mul_comm (Real.log _) (A.localDefect _ _ _)] at law
  linarith [d.nonpos _ (generated_map (intMatrixCast ℚ (jointJetMatrix E e)) (generated_direct_sum generated_top (generated_lam E)))]

end SupportReduction
end AuxiliaryTheory
