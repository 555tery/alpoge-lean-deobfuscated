/- Reading edition
Uses monotonicity of weighted Witt relation spaces and integral root lifting to combine
arithmetic hypotheses into a bound for polynomial ratios.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

private theorem weight_at_most_mono_nat {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    weightAtMost p (fun _ : ν => n) K 1 (k : ℝ) ≤ weightAtMost p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem relation_space_mono2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (h : k ≤ k') : relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono_nat h))

private theorem IsLiftData.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : IsLiftData p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    IsLiftData p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, hHNonneg, hHStep, hH⟩ := h
  refine ⟨𝒳, h1.trans (weight_at_most_mono_nat hk), h2, fun Q hQ => ?_, H, hHNonneg, hHStep,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (relation_space_mono2 _ hk) _) (weight_at_most_mono_nat hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, weight_at_most_mono_nat hk hB, SetLike.le_def.1 (mul_le_mul' (relation_space_mono2 _ hk) (weight_at_most_mono_nat hk)) hB'⟩

private theorem BoundedRationalSpecialization.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : BoundedRationalSpecialization den num k ρ J c z τ M) (hk : k ≤ k') (hIndexJ : 0 ≤ J) :
    BoundedRationalSpecialization den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  hDenom6 := h.hDenom6
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hIndexJ)⟩

theorem ratio_bound_of_lifting_ingredients : weightedCopyRelationReduction := by
  intro hAdditionLaws hQuantMembership bound hIngredients γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨denBound, hDenBound, -⟩ := bound γ α den
  choose bound30 hBoundLe14 _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := hQuantMembership n (denBound + ∑ l, bound30 l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, hMainBound⟩ := hIngredients γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm hBound => ?_⟩
  have hIndexJ : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((hAdditionLaws F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((hAdditionLaws F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hMainBound F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) hIndexJ.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp hpProp s hden
    have hsum : ∀ l, bound30 l ≤ denBound + ∑ l, bound30 l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (PrimeCoordinates.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((hDenBound _ _).trans (Nat.le_add_right _ _)) (fun l => (hBoundLe14 l _ _).trans (hsum l)) hden hτ
      (hBound p (lt_of_le_of_lt (le_max_left _ _) hp) hpProp s)).mono (le_max_right _ _)

end ArithmeticCore.V.QuotientClosure
