/- Reading edition
Establishes rational volume identities for block matrices, projections and compositions,
and derives size bounds using entry estimates and denominator clearing.
-/

module

public import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace DegreeEstimates2
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have hActionPerm : ∀ z : ι → A.M.W, act2 A.M.W (equivMatrix ℚ e) z = fun k => z (e.symm k) := fun z =>
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) (fun k i h => by simp [equivMatrix,
        ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [hActionPerm] using hz
  · exact fun h => ⟨_, h, by simp [hActionPerm]⟩

theorem mem_sigmaTensor_iff {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [LocalModels.productSub, ← Finset.inf_univ_eq_iInf]
  refine mem_finset_inf.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (mem_comap2.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (arithmeticAction_of_selection_entries (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem sum_elim_restrict_eq {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := perm_matrix (Equiv.sumComm ι ι') X

theorem swap_directSum (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (blockSum2 S S') = blockSum2 S' S :=
  ext2 fun _ => by rw [mem_reindex]; exact and_comm

theorem swap_directSum_inf_kernel (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥) = blockSum2 S' S ⊓ SubmoduleModel.Sub.comap2 (fromCols t' t) ⊥ :=
  ext2 fun _ => by
    simp only [mem_reindex, mem_inf2, mem_prod2, mem_comap2, arithmeticAction_fromCols, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem generated_inf_kernel {S : A.M.Sub ι} (hS : A.Generated S) (t : Matrix κ ι ℚ) : A.Generated (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
  generated_inf hS (generated_comap t generated_bot)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem entriesBoundedBy_fromBlocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : entriesBoundedBy a N) (hb : entriesBoundedBy b N) (hc : entriesBoundedBy c N) (he : entriesBoundedBy e N) :
        entriesBoundedBy (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem entriesBoundedBy_zero : entriesBoundedBy (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem entriesBoundedBy_one [DecidableEq ι] : entriesBoundedBy (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem entriesBoundedBy_smul {g : Matrix κ ι ℚ} {N : ℝ} (hg : entriesBoundedBy g N) (x : ℚ) : entriesBoundedBy (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem entriesBoundedBy_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : entriesBoundedBy g N) (h : N ≤ N') : entriesBoundedBy g N' :=
  fun k i => (hg k i).trans h

theorem exists_rat_entry_bound {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : entriesBoundedBy g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ entriesBoundedBy g x := by
  obtain ⟨q, hq₀, hQLt⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact hQLt.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem mul_log_two_le_sizeLogCost (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [sizeLogCost]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem rowLogCost_le_sizeLogCost (g : Matrix ι ι ℤ) : logRowSupport g ≤ sizeLogCost (Fintype.card ι) := by
  classical
  rw [logRowSupport, sizeLogCost, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_cleared_size_le_log_denominator {g : Matrix κ ι ℚ} (hg : entriesBoundedBy g 1) :
    Real.log (matrixHeight (clearDenominators g)) ≤ Real.log (denominatorProduct g) := by
  have hd := denominatorProduct_pos g
  have le : matrixHeight (clearDenominators g) ≤ denominatorProduct g := Finset.sup_le fun p _ => by
    have e : ((clearDenominators g p.1 p.2 : ℤ) : ℚ) = denominatorProduct g * g p.1 p.2 :=
        congrFun (congrFun (intMatrixCast_clearDenominators g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((clearDenominators g p.1 p.2 : ℤ) : ℚ)| ≤ denominatorProduct g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (matrixHeight (clearDenominators g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : DegreeTheory A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem rationalVolume_le_sizeLogCost [DecidableEq ι] (hS : A.Generated S) {g s : Matrix ι ι ℚ} (hs : s * g =
    1) (hg : entriesBoundedBy g 1) :
    d.rationalVolume S g ≤ sizeLogCost (Fintype.card ι) := by
  have hd : (denominatorProduct g : ℚ) ≠ 0 := by exact_mod_cast (denominatorProduct_pos g).ne'
  have hs' : ((denominatorProduct g : ℚ)⁻¹ • s) * intMatrixCast ℚ (clearDenominators g) = 1 := by
    rw [intMatrixCast_clearDenominators, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (clearDenominators g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (intMatrixCast ℚ (clearDenominators g)).mulVec (fun i => (z i : ℚ)) = fun k =>
        ((clearDenominators g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((denominatorProduct g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have hKernelEq : nsmul_eq_zero_of_mem_kernel (clearDenominators g) S = ⊥ := by rw [nsmul_eq_zero_of_mem_kernel,
      comap_bot_of_leftInverse hs', inf_bot_eq]
  have hlg : FiniteRankModel.size2 (M := A.M) (S.map g) = FiniteRankModel.size2 S := by
    rw [FiniteRankModel.dim_eq_map_add_ker g S, comap_bot_of_leftInverse hs, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]
  have := d.commutant_bound_of_pow_sub (clearDenominators g) S hS inj
  have := rowLogCost_le_sizeLogCost (clearDenominators g)
  have := mul_le_mul_of_nonneg_left (log_cleared_size_le_log_denominator hg) (FiniteRankModel.dim_nonneg S)
  rw [DegreeTheory.rationalVolume, DegreeTheory.volume3, hKernelEq, d.deg_bot, hlg]
  linarith

theorem height_fst_le [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) :
    d.rationalVolume X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  have cast : intMatrixCast ℚ (projLeft ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [projLeft, one_apply, eq_comm]
  have hMapEqSumElim : ∀ x : ι' → A.M.W, act2 A.M.W (intMatrixCast ℚ (inclRight ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [arithmeticAction_apply, inclRight]
  have hKernelEq : nsmul_eq_zero_of_mem_kernel (projLeft ι ι') X = blockSum2 ⊥ (flat X) := ext2 fun x => by
    simp only [nsmul_eq_zero_of_mem_kernel, cast, mem_inf2, mem_comap2, mem_prod2, mem_bot2, arithmeticAction_fromCols,
        arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero, hMapEqSumElim]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, sum_elim_restrict_eq]
  have := d.cut X hX
  have := mul_log_two_le_sizeLogCost (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.rationalVolume_intMatrixCast hX, DegreeTheory.volume3, hKernelEq, d.blockSum _ _ generated_bot
      (generated_comap _ hX), d.deg_bot,
    ← Fintype.card_sum]
  linarith

theorem rationalVolume_swap_fromCols {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rationalVolume (swap X) (fromCols t' t) = d.rationalVolume X (fromCols t t') := by
  rw [← d.rationalVolume_reindex (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem rationalVolume_rightProjection_le [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Generated X) :
    d.rationalVolume X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ sizeLogCost (Fintype.card ι + Fintype.card ι') := by
  rw [← rationalVolume_swap_fromCols d hX, add_comm]
  exact height_fst_le d (generated_map _ hX)

theorem rationalVolume_fromCols_of_map_le2 [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') (t :
    Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rationalVolume (blockSum2 S S') (fromCols t t') = d.rationalVolume S' t' -
      d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols t t') ⊥) (fromCols (1 :
          Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← rationalVolume_swap_fromCols d (generated_direct_sum hS hS'), swap_directSum,
      d.rationalVolume_fromCols_of_map_le hS' hS t' t h, ← swap_directSum_inf_kernel,
    rationalVolume_swap_fromCols d (generated_inf_kernel (generated_direct_sum hS hS') _)]

theorem rationalVolume_directSum_snd [DecidableEq ι'] (hS : A.Generated S) (hS' : A.Generated S') :
    d.rationalVolume (blockSum2 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.Generated X → d.rationalVolume X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.rationalVolume_eq_zero_of_map_bot hX (le_bot_iff.1 (map_le_iff_le_comap3.2 (by rw [comap_zero2]; exact le_top)))
  have := d.rationalVolume_fromCols_of_map_le hS hS' (0 : Matrix Unit ι ℚ) 0
    ((map_le_iff_le_comap3.2 (by rw [comap_zero2]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (generated_direct_sum hS hS'), zero hS, comap_zero2, inf_top_eq] at this
  linarith

theorem rationalVolume_directSum_fst [DecidableEq ι] (hS : A.Generated S) (hS' : A.Generated S') :
    d.rationalVolume (blockSum2 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← rationalVolume_swap_fromCols d (generated_direct_sum hS hS'), swap_directSum, rationalVolume_directSum_snd d hS' hS]

theorem rationalVolume_mul_of_fixed_kernel [DecidableEq ι] (hS : A.Generated S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ SubmoduleModel.Sub.comap2 (p * g) ⊥ ≤ SubmoduleModel.Sub.comap2 (g - 1) ⊥) :
    d.rationalVolume S (p * g) = d.rationalVolume S g + d.rationalVolume (S.map g : A.M.Sub ι) p := by
  have hK := generated_inf_kernel hS (p * g)
  rw [← d.rationalVolume_mul_add_kernel hS p g, d.rationalVolume_congr_on hK h, d.rationalVolume_one hK, add_zero]

theorem rationalVolume_fromCols_zero_left (hS : A.Generated S) (hS' : A.Generated S') (t' : Matrix κ ι' ℚ) :
    d.rationalVolume (blockSum2 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalVolume S' t' := by
  classical
  have := d.rationalVolume_mul_add_kernel (generated_direct_sum hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hKernelEq : blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (fromCols (0 : Matrix κ ι ℚ) t') ⊥ =
      blockSum2 S (S' ⊓ SubmoduleModel.Sub.comap2 t' ⊥) :=
    ext2 fun x => by
      simp only [mem_inf2, mem_comap2, mem_prod2, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, and_assoc]
  have hMapEq12 : (blockSum2 S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, sup_eq_right]
    exact map_le_iff_le_comap3.2 (by rw [comap_zero2]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hKernelEq, hMapEq12, rationalVolume_directSum_snd d hS hS',
    rationalVolume_directSum_snd d hS (generated_inf_kernel hS' _), add_zero, zero_add] at this

theorem rationalVolume_fromRows_zero_bottom (hS : A.Generated S) (t : Matrix κ ι ℚ) :
    d.rationalVolume S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rationalVolume S t := by
  classical
  have := d.rationalVolume_mul_add_kernel hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hMapEq12 : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = blockSum2 (S.map t) ⊥ := ext2 fun y => by
    simp only [mem_map2, mem_prod2, mem_bot2, arithmeticAction_fromRows, arithmeticAction_zero_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', sum_elim_restrict_eq]⟩
  have hFromRowsZero : d.rationalVolume (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.rationalVolume_eq_zero_of_map_bot (generated_inf_kernel hS t) <| le_bot_iff.1 <| map_le_iff_le_comap3.2 fun x hx => by
      rw [mem_comap2, mem_bot2, arithmeticAction_fromRows, arithmeticAction_zero_apply, mem_bot2.1 (mem_comap2.1 hx.2),
          Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hFromRowsZero, hMapEq12,
    rationalVolume_directSum_fst d (generated_map t hS) generated_bot] at this
  linarith

end DegreeEstimates2
end AuxiliaryTheory
