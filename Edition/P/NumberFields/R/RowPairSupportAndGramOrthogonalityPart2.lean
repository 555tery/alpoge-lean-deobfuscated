/- Reading edition
Proves that simultaneous row shears agree with individual shears on each pair and uses
support restrictions and Gram orthogonality to establish the pair reduction.
-/

import P.NumberFields.R.RowGramBoundByPairSupportReductionPart2
import P.NumberFields.F.FramePreservationUnderPairedRowShearsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace SaturatedPairRestrictionLaw

theorem injective_unit_pair_of_ne {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section PointDifferenceCriterion

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top_eq {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hNonzero
    have h : top β' ≠ top β := fun h => hNonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem add_scaled_rows_eq_shear_on_pair (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    inverseBasisMatrix top bot t w α = rowShear (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [inverseBasisMatrix, rowShear, sum_ite_top_eq hinj β]
    simp
  · simp [inverseBasisMatrix, rowShear, hsep]

theorem shear_sub_after_add_scaled_rows (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : ResidueClosureWittVectors p)
    (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    rowShear (top β) (bot β) (t' - u) (inverseBasisMatrix top bot u w) α = rowShear (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [inverseBasisMatrix, rowShear, sum_ite_top_eq hinj β]
    simp [hsep]
    ring
  · simp [inverseBasisMatrix, rowShear, hsep]

theorem shear_sub_eq_off_pair (β : B) (t' u : ResidueClosureWittVectors p) (w : Matrix σ A (ResidueClosureWittVectors p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    rowShear (top β) (bot β) (t' - u) (inverseBasisMatrix top bot u w) α = inverseBasisMatrix top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [rowShear, inverseBasisMatrix, h]

end PointDifferenceCriterion

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → SampleDomain → ZMod (p ^ n)}

theorem combination_eq_of_agree_on_support (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) (hM' : IsFrame2 M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hDataZ hM hs, hr.sub Z M' (Function.Embedding.subtype S) a hDataZ hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem gram_eq_zero_of_disjoint_row_support [DecidableEq σ] (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : pairing2 (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b hDataZ hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [EffectiveMixedShimuraModelForm.blockMinGram, hxy]
  · simp [hb y hy]

theorem gram_restrict_eq_norm_sq [DecidableEq σ] (hr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (ResidueClosureWittVectors p)} (hM : IsFrame2 M) (hM' : IsFrame2 M') {a e : σ × Fin n → ℝ≥0}
    (hAgree11 : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    pairing2 (ξ Z M a) (ξ Z M e) = norm2 (ξ Z M' e) ^ 2 := by
  have hsq : norm2 (ξ Z M' e) ^ 2 = pairing2 (ξ Z M' e) (ξ Z M' e) := by simp [MetricCone.pairing2]
  rw [hsq, hr.gram Z M a e hDataZ hM, hr.gram Z M' e e hDataZ hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [hAgree11 x (hxy ▸ hy)]
    · simp [EffectiveMixedShimuraModelForm.blockMinGram, hxy]
  · simp [he y hy]

end SaturatedPairRestrictionLaw

open Classical in
theorem row_pair_support_reduction : SaturatedPairRestrictionLaw := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c hDataZ hw hinj hP
  obtain ⟨B₀, hBaseFiber, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, IsFrame2 (inverseBasisMatrix top bot t w) := fun t => SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows hinj t hw
  have hUpdatePreserves : ∀ (t : ResidueClosureWittVectors p) {M : Matrix σ A (ResidueClosureWittVectors p)}, IsFrame2 M → IsFrame2 (rowShear (top β) (bot β) t M) :=
    fun t _ hM => SlopeEstimates.RowShearEstimates.is_frame_add_scaled_rows (SaturatedPairRestrictionLaw.injective_unit_pair_of_ne (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := restrictPairWeights (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have hAgree11 : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have hXiEqSingleUpdate : ∀ t, ξ Z (inverseBasisMatrix top bot t w) e = ξ Z (rowShear (top β) (bot β) t w) e := fun t =>
    SaturatedPairRestrictionLaw.combination_eq_of_agree_on_support hr hDataZ S (hframe t) (hUpdatePreserves t hw) (SaturatedPairRestrictionLaw.add_scaled_rows_eq_shear_on_pair hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 hBaseFiber h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (hXiEqSingleUpdate s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra hTNotMem
    exact ht ((hB t hTNotMem _ (WittVector.teichmuller_coeff_zero p t)).1.trans (hXiEqSingleUpdate _).symm)
  have hDegLe : c.degree4 ≤ pairedMassDifference κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold pairedMassDifference
    rw [Finset.sum_eq_single β]
    · intro β' _ hNonzero
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hNonzero (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNonzero (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [EffectiveMixedShimuraModelForm.mass2, h1, h2]
    · simp
  have hValLe : ∀ v, pairing2 (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) e) ≤
      c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors p) w) a) := by
    intro v
    set u : ResidueClosureWittVectors p := (N v : ResidueClosureWittVectors p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [hAgree11 x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have hReductionEqCoeff : residueProjectivePoint (N v : ZMod p) = ((u.coeff 0 : PrimeCoordinates.PrimeFieldClosure p) : OnePoint (PrimeCoordinates.PrimeFieldClosure p)) := by
      simp only [residueProjectivePoint, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 hBaseFiber h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : norm2 (ξ Z w e) ^ 2 ≤ c.localPairing (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot u w) e) := by
      rw [hReductionEqCoeff, hXiEqSingleUpdate]
      exact (hB _ huB u rfl).2
    have hcst : pairing2 (LocalModels.ProjectiveFiltration.constantLift (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) (ξ Z (inverseBasisMatrix top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (LocalModels.ProjectiveFiltration.tendsto_gram_genericFiber _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : PrimeCoordinates.PrimeFieldClosure p => (t : OnePoint (PrimeCoordinates.PrimeFieldClosure p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra hTNotMem
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : IsFrame2 (rowShear (top β) (bot β) (t' - u) (inverseBasisMatrix top bot u w)) := hUpdatePreserves _ (hframe u)
        have h1 := SaturatedPairRestrictionLaw.combination_eq_of_agree_on_support hr hDataZ (fun α => ¬ S α) hw' (hframe u)
          (SaturatedPairRestrictionLaw.shear_sub_eq_off_pair β t' u w) hr0
        have h2 := SaturatedPairRestrictionLaw.combination_eq_of_agree_on_support hr hDataZ S hw' (hUpdatePreserves t' hw)
          (SaturatedPairRestrictionLaw.shear_sub_after_add_scaled_rows hinj β t' u w) he0
        beta_reduce
        rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, (hB t hTNotMem t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (SaturatedPairRestrictionLaw.gram_eq_zero_of_disjoint_row_support hr hDataZ S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (inverseBasisMatrix top bot u w) a = ξ Z (inverseBasisMatrix top bot u w) e ⊞₂ ξ Z (inverseBasisMatrix top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r hDataZ (hframe u)
    have hValBound := LocalModels.ProjectiveFiltration.local_pairing_add_limit_le c (residueProjectivePoint (N v : ZMod p)) (ξ Z (inverseBasisMatrix top bot u w) e) (ξ Z (inverseBasisMatrix top bot u w) r)
    rw [hcst, ← hza] at hValBound
    rw [SaturatedPairRestrictionLaw.gram_restrict_eq_norm_sq hr hDataZ S (hframe u) hw hAgree11 he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hValLe v
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
