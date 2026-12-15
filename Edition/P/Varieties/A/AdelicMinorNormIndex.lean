/- Reading edition
Studies the maximal-minor norm of matrices under nonarchimedean absolute values and the
induced global index weight, proving invariance, boundedness and submodularity on column
spans.
-/

import P.Varieties.A.AdelicSlopesAndInvariants

noncomputable section

open Matrix

namespace ProjectiveVarieties2.K.placesTheta
variable {E L ι ι' σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ]
  [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}
set_option linter.unusedSectionVars false

theorem minor_le_normFromZero (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) (I : σ → ι) : v (S.submatrix I id).det ≤ norm2 v S :=
  le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Set.finite_range _).bddAbove I

theorem minorNorm_le_of_minors_le {S : Matrix ι σ L} {B : ℝ} (h0 : 0 ≤ B) (h : ∀ I, v (S.submatrix I id).det ≤ B) : norm2 v S ≤ B :=
  Real.iSup_le h h0

theorem normOf_nonneg (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : 0 ≤ norm2 v S := Real.iSup_nonneg fun _ => v.nonneg _

theorem exists_minor_eq_norm {S : Matrix ι σ L} (h : 0 < norm2 v S) : ∃ I, v (S.submatrix I id).det = norm2 v S := by
  cases isEmpty_or_nonempty (σ → ι)
  · exact absurd (Real.iSup_of_isEmpty _) h.ne'
  · exact exists_eq_ciSup_of_finite

theorem linearIndependent_of_norm_pos {S : Matrix ι σ L} (h : 0 < norm2 v S) : LinearIndependent L Sᵀ := by
  obtain ⟨I, hI⟩ := exists_minor_eq_norm h
  have : (S.submatrix I id).det ≠ 0 := fun e => by rw [e, map_zero] at hI; exact h.ne hI
  exact LinearIndependent.of_comp (LinearMap.funLeft L L I)
    (linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 this.isUnit))

theorem det_mul_eq_sum_minors (k : Matrix σ ι L) (S : Matrix ι σ L) :
    (k * S).det = ∑ J : σ → ι, (∏ s, k s (J s)) * (S.submatrix J id).det := by
  have e : k * S = Matrix.of fun s => ∑ j, k s j • S j := by
    ext s t; simp [mul_apply, Finset.sum_apply]
  rw [e]
  refine ((detRowAlternating (R := L) (n := σ)).toMultilinearMap.map_sum fun s j => k s j • S j).trans ?_
  exact Finset.sum_congr rfl fun J _ =>
    (detRowAlternating (R := L) (n := σ)).toMultilinearMap.map_smul_univ (fun s => k s (J s)) fun s => S (J s)

theorem minorNorm_mul_le (hNonarch3 : IsNonarchimedean v) (k : Matrix ι' ι L) (S : Matrix ι σ L) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ i j, v (k i j) ≤ c) : norm2 v (k * S) ≤ c ^ Fintype.card σ * norm2 v S := by
  have h0 : 0 ≤ c ^ Fintype.card σ * norm2 v S := mul_nonneg (pow_nonneg c0 _) (normOf_nonneg v S)
  refine minorNorm_le_of_minors_le h0 fun I => ?_
  rw [show (k * S).submatrix I id = k.submatrix I id * S from rfl, det_mul_eq_sum_minors]
  refine Finset.sum_induction _ (fun x => v x ≤ c ^ Fintype.card σ * norm2 v S) (fun a b ha hb => (hNonarch3 a b).trans (max_le ha hb))
    (by rw [map_zero]; exact h0) fun J _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_mul ?_ (minor_le_normFromZero v S J) (v.nonneg _) (pow_nonneg c0 _)
  refine (Finset.prod_le_prod₀ (fun s _ => v.nonneg _) fun s _ => h (I s) (J s)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ]

theorem norm_reindex_cols (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) (ε : τ ≃ σ) : norm2 v (S.submatrix id ε) = norm2 v S := by
  refine le_antisymm (minorNorm_le_of_minors_le (normOf_nonneg _ _) fun I => ?_) (minorNorm_le_of_minors_le (normOf_nonneg _ _) fun I => ?_)
  · refine le_of_eq_of_le ?_ (minor_le_normFromZero v S (I ∘ ε.symm))
    rw [← det_submatrix_equiv_self ε (S.submatrix (I ∘ ε.symm) id)]
    congr 2; ext; simp
  · refine le_of_eq_of_le ?_ (minor_le_normFromZero v _ (I ∘ ε))
    rw [← det_submatrix_equiv_self ε (S.submatrix I id)]
    rfl

theorem bound (hNonarch3 : IsNonarchimedean v) (g : Matrix ι ι L) (hDetNe42 : g.det ≠ 0) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ L), norm2 v S ≤ c ^ Fintype.card σ * norm2 v (g * S) := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun p : ι × ι => v (g⁻¹ p.1 p.2)).bddAbove
  refine ⟨max 1 c, le_max_left _ _, fun σ _ _ S => ?_⟩
  have := minorNorm_mul_le hNonarch3 g⁻¹ (g * S) (zero_le_one.trans (le_max_left 1 c)) fun i j => (hc ⟨(i, j), rfl⟩).trans (le_max_right _ _)
  rwa [nonsing_inv_mul_cancel_left _ _ hDetNe42.isUnit] at this

section
variable (loc : Local2) (hNonarch3 : IsNonarchimedean v)
include loc hNonarch3

theorem norm_mul_right (S : Matrix ι σ L) (h : Matrix σ σ L) : norm2 v (S * h) = norm2 v S * v h.det :=
  ((loc L ι σ Unit v hNonarch3).1 1 S h).2.1

theorem norm_pos_of_linearIndependent {S : Matrix ι σ L} (h : LinearIndependent L Sᵀ) : 0 < norm2 v S := ((loc L ι σ Unit v hNonarch3).1 1 S 1).2.2.1 h

theorem norm_le_one_of_entries {S : Matrix ι σ L} (h : ∀ i j, v (S i j) ≤ 1) : norm2 v S ≤ 1 := by
  have := minorNorm_mul_le hNonarch3 S (1 : Matrix σ σ L) zero_le_one h
  rwa [Matrix.mul_one, one_pow, one_mul, ((loc L σ σ Unit v hNonarch3).1 1 1 1).2.2.2 id (fun i hi => absurd ⟨i, rfl⟩ hi),
    submatrix_id_id, det_one, map_one] at this

theorem exists_integral_normalization {X : Matrix ι σ L} (h : 0 < norm2 v X) : ∃ (I : σ → ι) (X' : Matrix ι σ L) (k : Matrix σ σ L), X = X' * k ∧
    X'.submatrix I id = 1 ∧ (∀ i j, v (X' i j) ≤ 1) ∧ v k.det = norm2 v X := by
  obtain ⟨I, hI⟩ := exists_minor_eq_norm h
  have u : IsUnit (X.submatrix I id).det := Ne.isUnit fun e => by rw [e, map_zero] at hI; exact h.ne hI
  have e := nonsing_inv_mul_cancel_right _ X u
  have o : (X * (X.submatrix I id)⁻¹).submatrix I id = 1 := mul_nonsing_inv _ u
  refine ⟨I, _, _, e.symm, o, fun i j => ?_, hI⟩
  generalize X * (X.submatrix I id)⁻¹ = Y at e o
  have h1 := norm_mul_right loc hNonarch3 Y (X.submatrix I id)
  rw [e, hI] at h1
  have h2 : norm2 v Y = 1 := by
    have := mul_right_cancel₀ h.ne' ((one_mul _).trans h1)
    exact this.symm
  have h3 : Y.submatrix (Function.update I j i) id = (1 : Matrix σ σ L).updateRow j (Y i) := by
    rw [← o]; ext s t
    by_cases q : s = j
    · subst q; simp
    · simp [updateRow_ne q, Function.update_of_ne q]
  have := minor_le_normFromZero v Y (Function.update I j i)
  rwa [h3, ← cramer_transpose_apply, transpose_one, cramer_one, h2] at this

theorem norm_fromCols_le (X : Matrix ι σ L) (Y : Matrix ι τ L) : norm2 v (fromCols X Y) ≤ norm2 v X * norm2 v Y := by
  rcases (normOf_nonneg v (fromCols X Y)).eq_or_lt with h | h
  · exact h ▸ mul_nonneg (normOf_nonneg _ _) (normOf_nonneg _ _)
  obtain ⟨-, X', k, rfl, -, x1, e⟩ := exists_integral_normalization loc hNonarch3 (norm_pos_of_linearIndependent (S := X) loc hNonarch3 ((linearIndependent_of_norm_pos h).comp _ Sum.inl_injective))
  obtain ⟨-, Y', l, rfl, -, one_le_y, e'⟩ := exists_integral_normalization loc hNonarch3 (norm_pos_of_linearIndependent (S := Y) loc hNonarch3 ((linearIndependent_of_norm_pos h).comp _ Sum.inr_injective))
  have : fromCols (X' * k) (Y' * l) = fromCols X' Y' * fromBlocks k 0 0 l := by simp [fromCols_mul_fromBlocks]
  rw [this, norm_mul_right loc hNonarch3, det_fromBlocks_zero₂₁, map_mul, e, e']
  refine mul_le_of_le_one_left (mul_nonneg (normOf_nonneg _ _) (normOf_nonneg _ _)) (norm_le_one_of_entries loc hNonarch3 ?_)
  rintro i (j | j)
  exacts [x1 i j, one_le_y i j]

theorem reduce {X : Matrix ι σ L} {I : σ → ι} (o : X.submatrix I id = 1) (x1 : ∀ i j, v (X i j) ≤ 1) (k : Matrix σ σ L)
    (Y : Matrix ι τ L) : norm2 v (fromCols (X * k) Y) = norm2 v (Y - X * Y.submatrix I id) * v k.det := by
  have : fromCols (X * k) Y = fromCols X (Y - X * Y.submatrix I id) * fromBlocks k (Y.submatrix I id) (0 : Matrix τ σ L) (1 : Matrix τ τ L) := by
    rw [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, Matrix.mul_one, add_sub_cancel]
  rw [this, norm_mul_right loc hNonarch3, det_fromBlocks_zero₂₁, det_one, mul_one]
  congr 1
  have z : (Y - X * Y.submatrix I id).submatrix I id = 0 := by
    have : (X * Y.submatrix I id).submatrix I id = Y.submatrix I id := by
      rw [show (X * Y.submatrix I id).submatrix I id = X.submatrix I id * Y.submatrix I id from rfl, o, Matrix.one_mul]
    exact sub_eq_zero.2 this.symm
  generalize Y - X * Y.submatrix I id = Z at z
  refine le_antisymm ((norm_fromCols_le loc hNonarch3 X Z).trans (mul_le_of_le_one_left (normOf_nonneg _ _) (norm_le_one_of_entries loc hNonarch3 x1)))
    (minorNorm_le_of_minors_le (normOf_nonneg _ _) fun J => le_of_eq_of_le ?_ (minor_le_normFromZero v _ (Sum.elim I J)))
  have : (fromCols X Z).submatrix (Sum.elim I J) id = fromBlocks 1 0 (X.submatrix J id) (Z.submatrix J id) := by
    rw [← o, ← z]; ext (a | a) (b | b) <;> rfl
  rw [this, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem minorNorm_submodular {X : Matrix ι σ L} (h : 0 < norm2 v X) (Y : Matrix ι τ L) (Z : Matrix ι ρ L) :
    norm2 v X * norm2 v (fromCols X (fromCols Y Z)) ≤ norm2 v (fromCols X Y) * norm2 v (fromCols X Z) := by
  obtain ⟨I, X', k, rfl, o, x1, e⟩ := exists_integral_normalization loc hNonarch3 h
  rw [reduce loc hNonarch3 o x1, reduce loc hNonarch3 o x1, reduce loc hNonarch3 o x1, ← e]
  have : fromCols Y Z - X' * (fromCols Y Z).submatrix I id = fromCols (Y - X' * Y.submatrix I id) (Z - X' * Z.submatrix I id) := by
    ext a (b | b) <;> rfl
  rw [this]
  have := mul_le_mul_of_nonneg_left (norm_fromCols_le loc hNonarch3 (Y - X' * Y.submatrix I id) (Z - X' * Z.submatrix I id))
    (mul_nonneg (v.nonneg k.det) (v.nonneg k.det))
  linarith
end

theorem exists_nonzero_minor9 (loc : Local2) {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ I : σ → ι, (S.submatrix I id).det ≠ 0 := by
  classical
  have hNonarch3 : IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue E ℝ) := fun a b => by
    by_cases ha : a = 0
    · rw [ha, zero_add]; exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      rw [AbsoluteValue.trivial_apply ha]
      by_cases q : a + b = 0
      · rw [q, map_zero]; exact zero_le_one
      · rw [AbsoluteValue.trivial_apply q]
  have p := norm_pos_of_linearIndependent loc hNonarch3 h
  obtain ⟨I, hI⟩ := exists_minor_eq_norm p
  exact ⟨I, fun e => by rw [e, map_zero] at hI; exact p.ne hI⟩

theorem finite_nonunit_places3 (A : ProductFormulaStructure E L) {x : E} (x0 : x ≠ 0) : {p | A.v p (A.e p x) ≠ 1}.Finite := by
  refine ((A.fin x).union (A.fin x⁻¹)).subset fun p hp => ?_
  rcases lt_or_gt_of_ne hp with q | q
  · refine Or.inr ?_
    change 1 < A.v p (A.e p x⁻¹)
    rw [map_inv₀, map_inv₀]
    exact (one_lt_inv₀ ((A.v p).pos ((map_ne_zero _).2 x0))).2 q
  · exact Or.inl q

theorem det_map_submatrix (f : E →+* L) (S : Matrix ι σ E) (I : σ → ι) : ((S.map f).submatrix I id).det = f (S.submatrix I id).det :=
  (f.map_det _).symm

section
variable (loc : Local2) {A : ProductFormulaStructure E L} {g : A.P → Matrix ι ι L} (b : IsAdmissibleFamily A g)
include loc b

theorem minorNorm_pos {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) (p : A.P) : 0 < norm2 (A.v p) (g p * S.map (A.e p)) := by
  obtain ⟨I, hI⟩ := exists_nonzero_minor9 loc h
  obtain ⟨c, c1, hc⟩ := bound (A.hNonarch3 p) (g p) (b.1 p)
  have h1 := minor_le_normFromZero (A.v p) (S.map (A.e p)) I
  rw [det_map_submatrix] at h1
  exact pos_of_mul_pos_left ((((A.v p).pos ((map_ne_zero _).2 hI)).trans_le h1).trans_le
    ((hc σ _).trans_eq (mul_comm _ _))) (pow_nonneg (zero_le_one.trans c1) _)

theorem fin {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) :
    (Function.support fun p => Real.log (norm2 (A.v p) (g p * S.map (A.e p)))).Finite := by
  obtain ⟨I, hI⟩ := exists_nonzero_minor9 loc h
  refine ((b.2.union (finite_nonunit_places3 A hI)).union (Set.finite_iUnion fun J : σ → ι => A.fin (S.submatrix J id).det)).subset fun p hp => ?_
  by_contra q
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, not_lt] at q
  refine hp ?_
  have : norm2 (A.v p) (S.map (A.e p)) = 1 := le_antisymm (minorNorm_le_of_minors_le zero_le_one fun J => by rw [det_map_submatrix]; exact q.2 J)
    (by rw [← q.1.2, ← det_map_submatrix]; exact minor_le_normFromZero _ _ I)
  beta_reduce
  rw [(((loc L ι σ Unit _ (A.hNonarch3 p)).1 (g p) _ 1).1 q.1.1).1, this, Real.log_one]

theorem indexWeight_mul_right {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) {k : Matrix σ σ E} (hDetNe41 : k.det ≠ 0) :
    indexWeight A g (S * k) = indexWeight A g S := by
  have : ∀ p, Real.log (norm2 (A.v p) (g p * (S * k).map (A.e p))) =
      Real.log (norm2 (A.v p) (g p * S.map (A.e p))) + Real.log (A.v p (A.e p k.det)) := fun p => by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, norm_mul_right loc (A.hNonarch3 p), (A.e p).map_det]
    exact Real.log_mul (minorNorm_pos loc b h p).ne' ((A.v p).ne_zero (((A.e p).map_det k).symm.trans_ne ((map_ne_zero _).2 hDetNe41)))
  have f2 : (Function.support fun p => Real.log (A.v p (A.e p k.det))).Finite :=
    (finite_nonunit_places3 A hDetNe41).subset fun p hp e => hp ((congrArg Real.log e).trans Real.log_one)
  unfold indexWeight
  rw [finsum_congr this, finsum_add_distrib (fin loc b h) f2, A.prod _ hDetNe41, add_zero]

theorem indexWeight_eq_of_span_eq {S : Matrix ι σ E} {T : Matrix ι τ E} (h : LinearIndependent E Sᵀ) (h' : LinearIndependent E Tᵀ)
    (e : Submodule.span E (Set.range Sᵀ) = Submodule.span E (Set.range Tᵀ)) : indexWeight A g S = indexWeight A g T := by
  let ε : σ ≃ τ := Fintype.equivOfCardEq (by rw [← finrank_span_eq_card h, ← finrank_span_eq_card h', e])
  have : ∀ s, ∃ c : σ → E, ∑ i, c i • Sᵀ i = Tᵀ (ε s) := fun s =>
    (Submodule.mem_span_range_iff_exists_fun E).1 (e ▸ Submodule.subset_span ⟨_, rfl⟩)
  choose c hc using this
  have q : T.submatrix id ε = S * (Matrix.of c)ᵀ := by
    ext i s
    have := congrFun (hc s) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply] at this
    simp [mul_apply, ← this, mul_comm]
  obtain ⟨I, hI⟩ := exists_nonzero_minor9 loc (S := T.submatrix id ε) (h'.comp ε ε.injective)
  rw [q, show (S * (Matrix.of c)ᵀ).submatrix I id = S.submatrix I id * (Matrix.of c)ᵀ from rfl, det_mul] at hI
  rw [← indexWeight_mul_right loc b h (right_ne_zero_of_mul hI), ← q]
  unfold indexWeight
  exact congrArg _ (finsum_congr fun p => congrArg _ (norm_reindex_cols (A.v p) (g p * T.map (A.e p)) ε))

theorem indexWeight_bounded : ∃ C, ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E), LinearIndependent E Sᵀ → indexWeight A g S ≤ C := by
  classical
  choose c c1 hc using fun p => bound (A.hNonarch3 p) (g p) (b.1 p)
  refine ⟨-∑ᶠ p, if IsIntegralUnimodular (A.v p) (g p) then 0 else -Real.log (c p ^ Fintype.card ι), fun σ _ _ S h => ?_⟩
  obtain ⟨I, hI⟩ := exists_nonzero_minor9 loc h
  have o : (S * (S.submatrix I id)⁻¹).submatrix I id = 1 := mul_nonsing_inv _ hI.isUnit
  rw [← indexWeight_mul_right loc b h (isUnit_nonsing_inv_det _ hI.isUnit).ne_zero]
  generalize S * (S.submatrix I id)⁻¹ = T at o
  have hT : LinearIndependent E Tᵀ := LinearIndependent.of_comp (LinearMap.funLeft E E I)
    (linearIndependent_cols_iff_isUnit.2 (o ▸ isUnit_one : IsUnit (T.submatrix I id)))
  have cd : Fintype.card σ ≤ Fintype.card ι := hT.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card E)
  refine neg_le_neg (finsum_le_finsum (b.2.subset fun p hp u => hp (if_pos u)) (fin loc b hT) fun p => ?_)
  have h1 := minor_le_normFromZero (A.v p) (T.map (A.e p)) I
  rw [det_map_submatrix, o, det_one, map_one, map_one] at h1
  beta_reduce
  split_ifs with u
  · rw [(((loc L ι σ Unit _ (A.hNonarch3 p)).1 (g p) _ 1).1 u).1]; exact Real.log_nonneg h1
  · rw [neg_le_iff_add_nonneg', ← Real.log_mul (pow_pos (zero_lt_one.trans_le (c1 p)) _).ne' (minorNorm_pos loc b hT p).ne']
    exact Real.log_nonneg (h1.trans ((hc p σ _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (c1 p) cd) (normOf_nonneg _ _))))

theorem indexWeight_submodular {X : Matrix ι σ E} {Y : Matrix ι τ E} {Z : Matrix ι ρ E} (h0 : LinearIndependent E Xᵀ)
    (h1 : LinearIndependent E (fromCols X Y)ᵀ) (h2 : LinearIndependent E (fromCols X Z)ᵀ)
    (h3 : LinearIndependent E (fromCols X (fromCols Y Z))ᵀ) :
    indexWeight A g (fromCols X Y) + indexWeight A g (fromCols X Z) ≤ indexWeight A g X + indexWeight A g (fromCols X (fromCols Y Z)) := by
  unfold indexWeight
  rw [← neg_add, ← neg_add, ← finsum_add_distrib (fin loc b h1) (fin loc b h2), ← finsum_add_distrib (fin loc b h0) (fin loc b h3)]
  refine neg_le_neg (finsum_le_finsum (((fin loc b h0).union (fin loc b h3)).subset (Function.support_add _ _))
    (((fin loc b h1).union (fin loc b h2)).subset (Function.support_add _ _)) fun p => ?_)
  beta_reduce
  rw [← Real.log_mul (minorNorm_pos loc b h0 p).ne' (minorNorm_pos loc b h3 p).ne', ← Real.log_mul (minorNorm_pos loc b h1 p).ne' (minorNorm_pos loc b h2 p).ne']
  refine Real.log_le_log (mul_pos (minorNorm_pos loc b h0 p) (minorNorm_pos loc b h3 p)) ?_
  simp only [fromCols_map, mul_fromCols]
  exact minorNorm_submodular loc (A.hNonarch3 p) (minorNorm_pos loc b h0 p) _ _
end

theorem exists_basis_matrix (U : Submodule E (ι → E)) : ∃ (n : ℕ) (S : Matrix ι (Fin n) E), LinearIndependent E Sᵀ ∧
    Submodule.span E (Set.range Sᵀ) = U := by
  let β := Module.finBasis E U
  refine ⟨_, (Matrix.of (U.subtype ∘ β))ᵀ, β.linearIndependent.map' U.subtype U.ker_subtype, ?_⟩
  change Submodule.span E (Set.range (U.subtype ∘ β)) = U
  rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]

theorem fromCols_basis_of_disjoint {X : Matrix ι σ E} {Y : Matrix ι τ E} {U W : Submodule E (ι → E)}
    (x : LinearIndependent E Xᵀ ∧ Submodule.span E (Set.range Xᵀ) = U)
    (y : LinearIndependent E Yᵀ ∧ Submodule.span E (Set.range Yᵀ) = W) (d : Disjoint U W) :
    LinearIndependent E (fromCols X Y)ᵀ ∧ Submodule.span E (Set.range (fromCols X Y)ᵀ) = U ⊔ W := by
  have : (fromCols X Y)ᵀ = Sum.elim Xᵀ Yᵀ := by ext (a | a) i <;> rfl
  rw [this]
  exact ⟨x.1.sum_type y.1 (by rw [x.2, y.2]; exact d), by
    rw [← x.2, ← y.2, ← Submodule.span_union]; exact congrArg _ (Set.Sum.elim_range _ _)⟩
end ProjectiveVarieties2.K.placesTheta

namespace ProjectiveVarieties2.K
open placesTheta

theorem global_index_of_local : Local2 → SubmodularDegreeExists := by
  intro loc E L ι _ _ _ _ _ _ A g b
  choose n B hB using exists_basis_matrix (E := E) (ι := ι)
  obtain ⟨C, hC⟩ := indexWeight_bounded loc b
  refine ⟨fun U => indexWeight A g (B U), ⟨C, ?_⟩, fun U W => ?_, fun σ _ _ S h => ⟨indexWeight_eq_of_span_eq loc b h (hB _).1 (hB _).2.symm, fin loc b h⟩⟩
  · rintro _ ⟨U, rfl⟩
    exact hC _ _ (hB U).1
  · obtain ⟨U', d1, e1⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : U ⊓ W ≤ U)
    obtain ⟨W', d2, e2⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ W ≤ W)
    have d3 : Disjoint (U ⊓ W ⊔ U') W' := by
      rw [e1, disjoint_iff_inf_le]
      exact (le_inf (inf_le_inf_left U (le_sup_right.trans e2.le)) inf_le_right).trans (disjoint_iff_inf_le.1 d2)
    have g1 := fromCols_basis_of_disjoint (hB _) (hB _) d1
    have g2 := fromCols_basis_of_disjoint (hB _) (hB _) d2
    have hComp10 := fromCols_basis_of_disjoint (hB _) (fromCols_basis_of_disjoint (hB _) (hB _) (d3.mono_left le_sup_right)) (d1.disjoint_sup_right_of_disjoint_sup_left d3)
    rw [sup_sup_distrib_left, e1, e2] at hComp10
    have := indexWeight_submodular loc b (hB (U ⊓ W)).1 g1.1 g2.1 hComp10.1
    rwa [indexWeight_eq_of_span_eq loc b g1.1 (hB U).1 (by rw [g1.2, e1, (hB U).2]), indexWeight_eq_of_span_eq loc b g2.1 (hB W).1 (by rw [g2.2, e2, (hB W).2]),
      indexWeight_eq_of_span_eq loc b hComp10.1 (hB (U ⊔ W)).1 (by rw [hComp10.2, (hB (U ⊔ W)).2])] at this
end ProjectiveVarieties2.K
