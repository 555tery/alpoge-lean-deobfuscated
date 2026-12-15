/- Reading edition
Shows that coordinate restriction preserves tangency and produces a diagonal auxiliary
Jacobian, then transfers local pair bounds back to obtain the explicit tangent minor
estimate.
-/

import P.Vojta.L.LogJacobianPlaceSumBoundStatements

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Height ArithmeticCore.V.Vojta
open Fintype (card)

namespace FinalBoundAssembly

variable {σ ν μ F : Type}

theorem pderiv_other_aux_coord_eq_zero [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (off_lines_criterion R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem rename_restricted_equation (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (off_lines_criterion (R ∘ k) l) = off_lines_criterion R (k l) := by
  simp only [off_lines_criterion, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem aeval_pderiv_restricted_equation [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (off_lines_criterion (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (off_lines_criterion R (k l))) := by
  rw [← rename_restricted_equation R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem restricted_aux_jacobian_eq_diagonal [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (off_lines_criterion (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (off_lines_criterion R (k i))) := by
  ext i j
  rw [Matrix.of_apply, aeval_pderiv_restricted_equation R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, pderiv_other_aux_coord_eq_zero R (hk.ne (Ne.symm hij)), map_zero]

theorem tangent_restrict_aux_coords [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : IsTangentData (off_lines_criterion R) x v) :
    IsTangentData (off_lines_criterion (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, hDetAux4, hWitness, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (off_lines_criterion R l)) ≠ 0 := by
    have := restricted_aux_jacobian_eq_diagonal R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (off_lines_criterion R i))) = _ from this,
      Matrix.det_diagonal] at hDetAux4
    exact fun l => Finset.prod_ne_zero_iff.1 hDetAux4 l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => hWitness s t, fun s l => ?_⟩
  · rw [← aeval_rename, rename_restricted_equation]
    exact h0 (k l)
  · rw [restricted_aux_jacobian_eq_diagonal R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have hNonzero : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [pderiv_other_aux_coord_eq_zero R hNonzero, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (aeval_pderiv_restricted_equation R hk x m l)

theorem coord_ne_zero_of_tangent_log_minor_ne_zero2 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : tangentLogMinor x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem local_pair_bound_of_restriction [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : LogMinorDiscrBound (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : LogMinorDiscrBound x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), tangentLogMinor x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := coord_ne_zero_of_tangent_log_minor_ne_zero2 x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end FinalBoundAssembly

open FinalBoundAssembly in
theorem assemble_final_tangent_minor_bound : FinalBoundAssembly := by
  intro hPrimeBound8 hLocal19 hAdm3 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with hIndexJ
  have hJNonneg : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have hRoot5 : 0 < baseBudget m β := by unfold baseBudget; positivity
  have hE : 2 ^ size (heightThreshold6 m β) ≤ tangentMinorTowerBound m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ hRoot5).trans (hAdm3 m β))
  by_cases hSomeZero : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := hSomeZero
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at hSomeZero
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : isAdmissibleTangentData m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      tangent_restrict_aux_coords R hk x v hT⟩
    rintro (i | j)
    · exact hSomeZero i
    · exact (e j).2
  have hN : (baseBudget m β : ℝ) * (1 + ((2 ^ size (heightThreshold6 m β) : ℕ) : ℝ)) ≤ tangentMinorTowerBound m β := by
    exact_mod_cast hAdm3 m β
  have hScale9 : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases hPowLeJ : ((2 ^ size (heightThreshold6 m β) : ℕ) : ℝ) ≤ J
  · rcases hPrimeBound8 F σ m β _ (R ∘ k) _ _ hP hPowLeJ with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := local_pair_bound_of_restriction x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ tangentMinorTowerBound m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := local_pair_bound_of_restriction x v hx _ (hLocal19 F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (baseBudget m β : ℝ) * (1 + J) at h1
    have h2 : (baseBudget m β : ℝ) * (1 + J) ≤ baseBudget m β * (1 + ((2 ^ size (heightThreshold6 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end ArithmeticCore.V.AtlasAssembly
