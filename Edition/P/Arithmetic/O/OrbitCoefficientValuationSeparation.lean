/- Reading edition
Multiplies strict lower bounds on distances from transformed roots to obtain a lower bound
on the displacement of some orbit polynomial coefficient.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial ArithmeticCore.UniformSelection.Core

theorem pow_card_lt_prod_of_forall_lt {α ι : Type} [LinearOrderedCommGroupWithZero α] {c : α} {f : ι → α} :
    ∀ s : Finset ι, s.Nonempty → (∀ i ∈ s, c < f i) → c ^ s.card < ∏ i ∈ s, f i := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro _ h
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    have h1 : c < f a := h a (Finset.mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simpa using h1
    · exact mul_lt_mul'' h1 (ih hs fun i hi => h i (Finset.mem_cons_of_mem hi)) zero_le' zero_le'

theorem exists_coeff_sub_val_gt_pow_card {L ι : Type} [Field L] [NumberField L] [Fintype ι] (w : pairConsistencyIndicator L) (θ : L)
    (σ : ι → L ≃ₐ[ℚ] L) (i₁ : ι) (hσ : σ i₁ = 1) (γ : L ≃ₐ[ℚ] L) (hθ : w.valuation L θ ≤ 1)
    (c : WithZero (Multiplicative ℤ)) (hc : ∀ i, c < w.valuation L (γ (σ i θ) - θ)) :
    ∃ k, c ^ Fintype.card ι < w.valuation L
      (γ ((∏ i, (X - Polynomial.C (σ i θ))).coeff k) - (∏ i, (X - Polynomial.C (σ i θ))).coeff k) := by
  by_contra imported_bound_spec
  push_neg at imported_bound_spec
  set F : L[X] := ∏ i, (X - Polynomial.C (σ i θ)) with hF
  have hEvalThetaZero : F.eval θ = 0 := by
    rw [hF, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hσ])
  have hMapEq42 : (F.map (γ : L →+* L)).eval θ = ∏ i, (θ - γ (σ i θ)) := by
    simp [hF, Polynomial.map_prod, eval_prod]
  have hle : w.valuation L ((F.map (γ : L →+* L) - F).eval θ) ≤ c ^ Fintype.card ι := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul, map_pow, coeff_sub, coeff_map]
    calc w.valuation L ((γ : L →+* L) (F.coeff k) - F.coeff k) * w.valuation L θ ^ k
        ≤ c ^ Fintype.card ι * 1 := mul_le_mul' (imported_bound_spec k) (pow_le_one' hθ k)
      _ = c ^ Fintype.card ι := mul_one _
  rw [eval_sub, hMapEq42, hEvalThetaZero, sub_zero, map_prod] at hle
  have hlt : c ^ (Finset.univ : Finset ι).card < ∏ i, w.valuation L (θ - γ (σ i θ)) :=
    pow_card_lt_prod_of_forall_lt _ ⟨i₁, Finset.mem_univ _⟩ fun i _ => by rw [Valuation.map_sub_swap]; exact hc i
  rw [Finset.card_univ] at hlt
  exact absurd hle (not_le.mpr hlt)

end ArithmeticCore.UniformSelection.Loc

open Polynomial ArithmeticCore.UniformSelection.Loc in
theorem ArithmeticCore.UniformSelection.Loc.exists_factor_of_surjective :
    ArithmeticCore.UniformSelection.Loc.OrbitPolynomialCoeffSeparation := by
  classical
  intro L _ _ w q C S H θ _ hApproxOf hint hDist8 γ hγ
  have hc : ∀ h : H, w.valuation L ((q : L) ^ C) < w.valuation L (γ ((h : L ≃ₐ[ℚ] L) θ) - θ) := by
    intro h
    have hout : γ * (h : L ≃ₐ[ℚ] L) ∉ S := by
      intro hm
      apply hγ
      have := H.mul_mem (hApproxOf hm) (H.inv_mem h.2)
      simpa using this
    have := hDist8 _ hout
    unfold ValuationAtMostPow at this
    rw [zpow_natCast, AlgEquiv.mul_apply] at this
    exact not_le.mp this
  obtain ⟨k, hk⟩ := exists_coeff_sub_val_gt_pow_card w θ (fun h : H => (h : L ≃ₐ[ℚ] L)) 1 rfl γ (hint 1) _ hc
  refine ⟨k, ?_⟩
  unfold ValuationAtMostPow
  have key : w.valuation L ((q : L) ^ ((Nat.card H * C : ℕ) : ℤ)) =
      w.valuation L ((q : L) ^ C) ^ Fintype.card H := by
    rw [zpow_natCast, Nat.card_eq_fintype_card, mul_comm, pow_mul, map_pow]
  try rw [← Nat.cast_mul]
  rw [key]
  exact not_le.mpr hk
