/- Reading edition
Proves monotonicity of form and exponential-polynomial heights under injective reindexing
and applies an auxiliary bound to show that nondegenerate exponential-polynomial sums do
not vanish on active subfamilies at sufficiently large indices.
-/

module
public import P.Roth.P.PolynomialExponentialSumBounds
public import P.Roth.A.ApproximationFormProductIdentity
public import P.Roth.B.BasicHeightLowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K]

private theorem iSup_cons_one_comp_le (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem formHeight_comp_le {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : formHeight2 (α ∘ f) ≤ formHeight2 α :=
  form_height_le_of_norm_le _ _ (fun w => iSup_cons_one_comp_le (fun y => w y) α f)
    (fun v => iSup_cons_one_comp_le (fun y => v y) α f)

private theorem exponentialPolynomialHeight_nonneg {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n →
    Polynomial K) : 0 ≤ exponentialPolynomialHeight e α P :=
  add_nonneg (form_height_nonneg α) (Finset.sum_nonneg fun i _ => form_height_nonneg _)

private theorem expPolyHeight_comp_le {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : exponentialPolynomialHeight e (α ∘ f) (P ∘ f) ≤
        exponentialPolynomialHeight e α P := by
  classical
  unfold exponentialPolynomialHeight
  have h1 := formHeight_comp_le α f
  have h2 : ∑ j, formHeight2 (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, formHeight2 (fun j : Fin (e + 1) => (P i).coeff j) := by
    have hMapAux4 := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => formHeight2 (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at hMapAux4 ⊢
    rw [← hMapAux4]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => form_height_nonneg _)
  linarith

private theorem subfamily_expPolySum_ne_zero {R : ℕ → ℕ → ℕ → ℕ} (hR : ExponentialPolynomialZeroBounds R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : hasNondegenerateBases α)
    (hdeg : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((maxSubsumBound R n e d : ℝ) + 1) * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (hNonzero : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : hasNondegenerateBases (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => hdeg _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using hNonzero _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + exponentialPolynomialHeight e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have hSize : (R r e d : ℝ) ≤ maxSubsumBound R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := expPolyHeight_comp_le e α P hg
  have hHNonneg := exponentialPolynomialHeight_nonneg e (α ∘ g) (P ∘ g)
  have hD := log_abs_discr_nonneg30 (K := K)
  have h1 : (R r e d : ℝ) * (1 + exponentialPolynomialHeight e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      maxSubsumBound R n e d * (1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul hSize (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem expPolySum_large_index_nonvanishing : nonvanishingTermSelection := by
  classical
  intro R hR K _ _ n e d hd α P hα hdeg k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have hNonzero : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, selectedExponentialTerms α P ι k l ≠ 0 := by
    intro J hIndexJ
    have h := subfamily_expPolySum_ne_zero hR hd α P hα hdeg hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => hNonzero _)
      (Finset.card_pos.2 hIndexJ)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, selectedExponentialTerms α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, selectedExponentialTerms α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have hI0Mem2 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, hI0Mem2⟩
  have hu : ∑ l, selectedExponentialTerms α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, hNonzero, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (hNonzero l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := selectedExponentialTerms α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI hIndicator2
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with hIndexJ
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, hIndexJ, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact hIndicator2 (Finset.eq_univ_of_forall h)
    have hiBound3 : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hiBound3
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [hIndexJ, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have hiBound3 : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hiBound3
    exact hsub J ⟨l, by simp [hIndexJ, hi]⟩

end ArithmeticCore.Roth2.Subspace2
