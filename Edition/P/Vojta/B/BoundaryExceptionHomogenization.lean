/- Reading edition
Lifts an exceptional polynomial relation on boundary coordinates to a normalized system by
block homogenization, controlling degrees and coefficients and recovering the original
polynomial by dehomogenization.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.G.GenericModelSpecializationByDenominators

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.V.Vojta ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.CenteredGaussianCombinations.ImportedModelPointExtension HeightFunctions MvPolynomial

namespace ExceptionalOfGridBoundaryExceptional

theorem growth_le_iterate_succ3 {G : ℕ → ℕ} (hG : Good G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem add_two_pow_self_le_lift2 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((growth_le_iterate_succ3 h.1 g 98).trans (h.2 g))

theorem add_sq_and_two_pow_le_add_two_pow_self (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem block_degree_padding_degree_le (D : ℕ) (α : S.σ →₀ ℕ) :
    (blockDegreePadding S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [blockDegreePadding, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ freeBlocks S, (D - Finsupp.weight (freeBlockWeight S) α b) ≤ ∑ _b ∈ freeBlocks S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (freeBlocks S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem total_degree_homogenize_with_le (p : MvPolynomial S.σ ℤ) :
    (blockHomogenize S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [blockHomogenize]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + blockDegreePadding S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (block_degree_padding_degree_le _ α)

theorem homogenize_coeff_natAbs_le (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((blockHomogenize S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [blockHomogenize, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem coeff_l1_norm_rename_of_injective3 {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def dehomogenizeVariable (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.GridBoundary lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem dehomogenize_homogenize_rename (hl : S.IsCompatibleLead lead) (H : MvPolynomial (S.GridBoundary lead) ℤ) :
    aeval (dehomogenizeVariable S lead) (blockHomogenize S lead (rename Subtype.val H)) = H := by
  erw [aeval_block_homogenize_of_lead_eq_one (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [dehomogenizeVariable, t.2]
  · intro s
    simp [dehomogenizeVariable, hl s]

end ExceptionalOfGridBoundaryExceptional

open ExceptionalOfGridBoundaryExceptional in
theorem system_exceptional_of_boundary : SystemExceptionOfBoundaryException := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, hHCondition, hHAux, hHConclusion⟩
  have hGRelation := add_two_pow_self_le_lift2 hGG' g
  have hGProperty := add_sq_and_two_pow_le_add_two_pow_self g
  refine ⟨blockHomogenize S lead (rename Subtype.val H), ?_, ⟨⟨_, homogenizeWith_weighted_homogeneous hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hHCondition
    rw [← dehomogenize_homogenize_rename hl H, h0, map_zero]
  · refine (total_degree_homogenize_with_le _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans hHAux.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := hGProperty.1.trans hGRelation
  · intro γ
    refine (homogenize_coeff_natAbs_le _ γ).trans ?_
    rw [coeff_l1_norm_rename_of_injective3 Subtype.val_injective]
    exact hHAux.2.trans (hGProperty.2.trans hGRelation)
  · rw [aeval_block_homogenize_of_lead_eq_one (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact hHConclusion

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
