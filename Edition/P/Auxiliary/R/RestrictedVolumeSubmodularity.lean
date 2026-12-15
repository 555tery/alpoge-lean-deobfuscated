/- Reading edition
Combines local defect submodularity over primes with denominator clearing to relate
restricted volumes and degrees, giving generated closure, image identities and an
approximate submodularity for restricted volume plus degree.
-/

module

public import P.Auxiliary.S.ShearAndScalingDegreeEstimates
public import P.Auxiliary.R.RelativeMeasureModularity

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem generated_inf_comap (h₀ : A.Generated S₀) (hU : A.Generated U) : A.Generated (S₀ ⊓ U.comap2 t) :=
    generated_inf h₀ (generated_comap t hU)

theorem map_inf_comap_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.comap2 t).map t = U := by
  rw [map_inf_comap, ht, top_inf_eq]

theorem restrictedHeight_block_error_le (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU :
    A.Generated U) {q : ℚ} (hq : 0 < q)
    (hn : entriesBoundedBy t q) : |d.restrictedVolume S₀ t U - (d.rationalVolume S₀ t - d.rationalVolume (blockSum2 S₀ U)
        (fromCols t (q • 1)) +
      FiniteRankModel.size2 U * Real.log q)| ≤ 3 * sizeLogCost (2 * Fintype.card ι + 1) := by
  classical
  set K := blockSum2 S₀ U ⊓ SubmoduleModel.Sub.comap2 (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with hKEq
  have hK : A.Generated K := generated_inf_kernel (generated_direct_sum h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hMemKIff : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      act2 A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [hKEq, mem_inf2, mem_prod2, mem_comap2, mem_bot2, arithmeticAction_fromCols, arithmeticAction_smul_apply,
        arithmeticAction_one_apply, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.comap2 t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := hMemKIff.1 hx
    rw [arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero]
    exact ⟨ha, mem_comap2.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.comap2 t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [arithmeticAction_fromRows, arithmeticAction_one_apply, arithmeticAction_smul_apply]
    refine hMemKIff.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (act2 A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.comap2 t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← SubmoduleModel.Sub.map_map2]; exact map_mono2 t fst
    · exact (congrArg (SubmoduleModel.Sub.map · _) e₂).trans_le ((SubmoduleModel.Sub.map_map2 _ _ _).symm.trans_le (map_mono2 _ graph))
  have up := degree_le_of_bounded_shear d (generated_inf_comap h₀ hU) hK one_pos
    (show entriesBoundedBy (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [entriesBoundedBy_one k i, entriesBoundedBy_zero k i])
    fst (by rw [← e₁, sub_self, comap_zero2]; exact le_top) image
  have down := degree_le_of_bounded_shear d hK (generated_inf_comap h₀ hU) one_pos
    (show entriesBoundedBy (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact entriesBoundedBy_one k i
      · refine entriesBoundedBy_mono (entriesBoundedBy_smul hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, comap_zero2]; exact le_top) image.symm
  have agree : K ≤ SubmoduleModel.Sub.comap2 (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [mem_comap2, mem_bot2, arithmeticAction_sub_apply, arithmeticAction_smul_apply, arithmeticAction_fromCols,
        arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_zero_apply,
        arithmeticAction_one_apply, add_zero,
      zero_add, (hMemKIff.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← map_smul_of_isUnit (neg_ne_zero.2 hq.ne').isUnit, ← map_inf_comap_eq ht U, ← image]
    refine ext2 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot2.1 (mem_comap2.1 (agree hx))
    rw [arithmeticAction_sub_apply, sub_eq_zero] at this
    rw [this]
  have scale := d.rationalVolume_congr_on hK agree
  have plus := d.rationalVolume_fromCols_of_map_le h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.rationalVolume_smul hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [DegreeTheory.restrictedVolume, abs_le, plus]
  constructor <;> linarith

theorem height_le_restrictedHeight_of_factor (h₀ : A.Generated S₀) (hS' : A.Generated S') {t' : Matrix Unit ι' ℚ}
    {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : entriesBoundedBy g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ SubmoduleModel.Sub.comap2 (t' - q • (t * g)) ⊥) :
    d.rationalVolume S' t' ≤ d.restrictedVolume S₀ t (S'.map t') + FiniteRankModel.size2 (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [SubmoduleModel.Sub.map_map2, ← map_smul_of_isUnit hq.isUnit]
    refine ext2 fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := mem_bot2.1 (mem_comap2.1 (h₂ hx))
    rw [arithmeticAction_sub_apply, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').comap2 t := le_inf h₁ (map_le_iff_le_comap3.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').comap2 t).map t = S'.map t' :=
    le_antisymm (map_le_iff_le_comap3.2 inf_le_right) (image.ge.trans (map_mono2 t le))
  have hX := generated_inf_comap (t := t) h₀ (generated_map t' hS')
  have := degree_le_of_bounded_shear d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [map_smul_of_isUnit hq.isUnit, image'])
  rwa [d.rationalVolume_smul hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem localTau_add_eq_rel_lift_sup [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localMapDefect ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 X X') =
      (A.pl ℓ).T.rel (A.placeImage ℓ (X ⊔ X')) (A.placeImage ℓ X ⊔ A.placeImage ℓ X') := by
  have cast : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [one_apply]
  rw [localMapDefect, cast, A.blockSum3, map_blockSum_fromCols, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2,
      SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.map_one2,
    SubmoduleModel.Sub.map_one2]

theorem localDefect_submodular [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : commutant_bound_of_pow_sub s (X ⊓ X') = commutant_bound_of_pow_sub s X ⊓ commutant_bound_of_pow_sub s X') :
    A.localMapDefect ℓ s X + A.localMapDefect ℓ s X' + A.localMapDefect ℓ (fromCols (1 : Matrix κ κ ℤ) 1)
        (blockSum2 (commutant_bound_of_pow_sub s X) (commutant_bound_of_pow_sub s X')) ≤
      A.localMapDefect ℓ s (X ⊔ X') + A.localMapDefect ℓ s (X ⊓ X') + A.localMapDefect ℓ (fromCols (1 :
          Matrix ι ι ℤ) 1) (blockSum2 X X') := by
  set T := (A.pl ℓ).T.toMeasuredSystem
  have val_sup_add_val_inf2 := T.rel_add_rel_eq_rel_sup_add_rel_inf (A.map_frobenius_lift2 ℓ s X) (A.map_frobenius_lift2 ℓ s X')
  have meet : T.rel (A.placeImage ℓ (commutant_bound_of_pow_sub s X) ⊓ A.placeImage ℓ (commutant_bound_of_pow_sub s X'))
      ((A.placeImage ℓ X).map s ⊓ (A.placeImage ℓ X').map s) ≤
      A.localMapDefect ℓ s (X ⊓ X') := by
    rw [← lift_inf2, ← h, localMapDefect, lift_inf2 ℓ X X']
    exact T.rel_anti_right _ (map_inf_le2 _ _ _)
  have join : T.rel (A.placeImage ℓ (commutant_bound_of_pow_sub s X ⊔ commutant_bound_of_pow_sub s X'))
      (A.placeImage ℓ (commutant_bound_of_pow_sub s X) ⊔ A.placeImage ℓ (commutant_bound_of_pow_sub s X')) +
      T.rel (A.placeImage ℓ (commutant_bound_of_pow_sub s X) ⊔ A.placeImage ℓ (commutant_bound_of_pow_sub s X'))
          ((A.placeImage ℓ X).map s ⊔ (A.placeImage ℓ X').map s) ≤
      A.localMapDefect ℓ s (X ⊔ X') + T.rel (A.placeImage ℓ (X ⊔ X')) (A.placeImage ℓ X ⊔ A.placeImage ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_frobenius_lift2 ℓ s X) (A.map_frobenius_lift2 ℓ s X'))
      (sup_le ((A.placeImage ℓ).mono le_sup_left) ((A.placeImage ℓ).mono le_sup_right)), ← SubmoduleModel.Sub.map_sup2,
          ← SubmoduleModel.Sub.map_sup2]
    exact (T.rel_triangle _ ((A.placeImage ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.rel_map_le _ _ _) _)
  rw [localTau_add_eq_rel_lift_sup, localTau_add_eq_rel_lift_sup, show A.localMapDefect ℓ s X + A.localMapDefect ℓ s X' =
      _ from val_sup_add_val_inf2, add_right_comm,
    add_right_comm (A.localMapDefect _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem tau_submodular [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.Generated X)
    (hX' : A.Generated X') (h : commutant_bound_of_pow_sub s (X ⊓ X') = commutant_bound_of_pow_sub s X ⊓
        commutant_bound_of_pow_sub s X') :
    A.tau2 s X + A.tau2 s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ (commutant_bound_of_pow_sub s X)
        (commutant_bound_of_pow_sub s X') ≤
      A.tau2 s (X ⊔ X') + A.tau2 s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ X X' := by
  have sum : A.globalMapDefect s X + A.globalMapDefect s X' + A.globalMapDefect (fromCols (1 : Matrix κ κ ℤ) 1)
      (blockSum2 (commutant_bound_of_pow_sub s X) (commutant_bound_of_pow_sub s X')) ≤
      A.globalMapDefect s (X ⊔ X') + A.globalMapDefect s (X ⊓ X') + A.globalMapDefect (fromCols (1 :
          Matrix ι ι ℤ) 1) (blockSum2 X X') := by
    simp only [globalMapDefect, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (localDefect_submodular ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (generated_direct_sum (generated_map (intMatrixCast ℚ s) hX) (generated_map (intMatrixCast ℚ s) hX'))
  have f₄ := d.summable s _ (generated_sup hX hX')
  have f₅ := d.summable s _ (generated_inf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (generated_direct_sum hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← tau_eq_toReal_extendedTau f₁, ← tau_eq_toReal_extendedTau f₂,
        ← tau_eq_toReal_extendedTau f₃, ← tau_eq_toReal_extendedTau f₄, ← tau_eq_toReal_extendedTau f₅,
        ← tau_eq_toReal_extendedTau f₆] at this
  simpa only [joinDefect_eq_localDefect, tau2] using this

theorem map_clearDenominators (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : commutant_bound_of_pow_sub (clearDenominators t) X = X.map t := by
  rw [commutant_bound_of_pow_sub, intMatrixCast_clearDenominators, map_smul_of_isUnit (IsUnit.mk0 _
      (by exact_mod_cast (denominatorProduct_pos t).ne'))]

theorem restrictedVolume_add_deg_eq (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.restrictedVolume S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap2 t) - d.deg (S₀ ⊓ SubmoduleModel.Sub.comap2 t ⊥) +
      A.tau2 (clearDenominators t) (S₀ ⊓ U.comap2 t) - FiniteRankModel.size2 U * Real.log (denominatorProduct t) := by
  have hInfComapEq : nsmul_eq_zero_of_mem_kernel (clearDenominators t) (S₀ ⊓ U.comap2 t) = S₀ ⊓ SubmoduleModel.Sub.comap2 t ⊥ := by
    rw [nsmul_eq_zero_of_mem_kernel, intMatrixCast_clearDenominators, comap_smul_of_isUnit (IsUnit.mk0 _
        (by exact_mod_cast (denominatorProduct_pos t).ne')), inf_assoc,
      ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq]
  rw [DegreeTheory.restrictedVolume, DegreeTheory.rationalVolume, DegreeTheory.volume3, hInfComapEq,
      map_clearDenominators, map_inf_comap_eq ht]
  ring

theorem restrictedHeight_deg_sup_inf_bound (h₀ : A.Generated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU :
    A.Generated U) (hU' : A.Generated U') :
    (d.restrictedVolume S₀ t U + d.deg U) + (d.restrictedVolume S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes,
        Real.log ℓ * A.localJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.restrictedVolume S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.restrictedVolume S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap2 t = (S₀ ⊓ U.comap2 t) ⊓ (S₀ ⊓ U'.comap2 t) := by
    rw [SubmoduleModel.Sub.comap_inf2, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap2 t = (S₀ ⊓ U.comap2 t) ⊔ (S₀ ⊓ U'.comap2 t) := by
    have hle : (S₀ ⊓ U.comap2 t) ⊔ (S₀ ⊓ U'.comap2 t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SubmoduleModel.Sub.comap2 t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap2 t) ⊔ (S₀ ⊓ U'.comap2 t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (comap_mono2 t bot_le)))
    conv_lhs => rw [← map_inf_comap_eq ht U, ← map_inf_comap_eq ht U', ← SubmoduleModel.Sub.map_sup2,
        SubmoduleModel.Sub.comap_map_eq2, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have val_sup_add_val_inf2 := tau_submodular d (clearDenominators t) (generated_inf_comap (t :=
      t) h₀ hU) (generated_inf_comap (t := t) h₀ hU')
    (by rw [← meet, map_clearDenominators, map_clearDenominators, map_clearDenominators, map_inf_comap_eq ht,
        map_inf_comap_eq ht, map_inf_comap_eq ht])
  have sup := d.sup_left (generated_inf_comap (t := t) h₀ hU) (generated_inf_comap (t := t) h₀ hU')
  have size2 := congrArg (· * Real.log (denominatorProduct t)) (FiniteRankModel.dim_sup_add_dim_inf U U')
  rw [map_clearDenominators, map_clearDenominators, map_inf_comap_eq ht, map_inf_comap_eq ht] at val_sup_add_val_inf2
  simp only [restrictedVolume_add_deg_eq d ht, meet, join]
  linarith

end DegreeEstimates2
end AuxiliaryTheory
