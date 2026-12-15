/- Reading edition
Builds a joint Jacobian system from base and fiber equations, proves it stays
nondegenerate with multiplicative tangent minors, and deduces either a small relation or
an explicit minor height bound.
-/

import P.AdditionalResults.D.DiscriminantTangentHeightDichotomy

namespace Bound3

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι → MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

section System
variable {α : Type} {a : α → Z} {G : Z → MvPolynomial Z ℤ} {x : Fin r → ι → F}

noncomputable def jacobianMatrix (r : ℕ) (G : Z → MvPolynomial Z ℤ) (R : ι → MvPolynomial (Z ⊕ ι) ℤ) :
    Z ⊕ Fin r × ι → MvPolynomial (Z ⊕ Fin r × ι) ℤ :=
  Sum.elim (fun i => rename .inl (G i)) fun v => rename (Sum.map id (Prod.mk v.1)) (R v.2)

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inl_mem_range_sumMap_iff {i : Z} :
    Sum.inl i ∈ range (Sum.map a (Prod.map (id : Fin r → Fin r) f)) ↔ i ∈ range a := by simp

omit [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] in
private theorem inr_mem_range_iff {j : Fin r} {b : ι} : Sum.inr (j, b) ∈ range (Sum.map a (Prod.map id f)) ↔ b ∈ range f := by
  simp

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem line_tangent_compatible (hz : HasFiniteDegreeSteps a G z) {w : Z ⊕ Fin r × ι → F} (h0 : ∀ s, w (.inl (a s)) = 0)
    (hw : ∀ l ∉ range (Sum.map a (Prod.map id f)), residueRatio (Sum.elim z fun v => x v.1 v.2) w (jacobianMatrix r G R l) = 0) :
    w ∘ .inl = 0 ∧ ∀ j, ∀ b ∉ range f, residueRatio (x j) (fun l => w (.inr (j, l))) (stableLead z (R b)) = 0 := by
  have h1 : w ∘ .inl = 0 := hz.unique _ h0 fun i hi => by
    have := hw (.inl i) (mt inl_mem_range_sumMap_iff.1 hi)
    rwa [jacobianMatrix, Sum.elim_inl, derivAlong_rename, Sum.elim_comp_inl] at this
  refine ⟨h1, fun j b hb => ?_⟩
  have h2 : Sum.elim z (x j) = (Sum.elim z fun v => x v.1 v.2) ∘ Sum.map id (Prod.mk j) := by ext (i | l) <;> rfl
  have h3 : (Sum.elim (0 : Z → F) fun l => w (.inr (j, l))) = w ∘ Sum.map id (Prod.mk j) := by
    ext (i | l)
    exacts [(congrFun h1 i).symm, rfl]
  rw [derivAlong_specialize, h2, h3, ← derivAlong_rename, ← hw (.inr (j, b)) (mt inr_mem_range_iff.1 hb), jacobianMatrix, Sum.elim_inr]

omit [NumberField F] [Fintype σ] [DecidableEq σ] in
private theorem nondegenerate_combined_system (hz : HasFiniteDegreeSteps a G z) (hx : ∀ j, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) (x j)) :
    HasFiniteDegreeSteps (Sum.map a (Prod.map id f)) (jacobianMatrix r G R) (Sum.elim z fun v => x v.1 v.2) where
  zero := by
    rintro (i | ⟨j, b⟩) hl
    · exact (aeval_rename _ _ _).trans (hz.zero i (mt inl_mem_range_sumMap_iff.2 hl))
    · rw [← (hx j).zero b (mt inr_mem_range_iff.2 hl), aeval_specialize3, jacobianMatrix, Sum.elim_inr, aeval_rename]
      congr 2
      ext (i | l) <;> rfl
  unique w h0 hw := by
    obtain ⟨h1, h2⟩ := line_tangent_compatible hz (fun s => h0 (.inl s)) hw
    ext (i | ⟨j, l⟩)
    · exact congrFun h1 i
    · exact congrFun ((hx j).unique _ (fun s => h0 (.inr (j, s))) (h2 j)) l

omit [NumberField F] in
private theorem tangent_frame_split_minor_product [Fintype α] [DecidableEq α] (hz : HasFiniteDegreeSteps a G z)
    (hx : ∀ j, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) (x j)) {v : α ⊕ Fin r × σ → Z ⊕ Fin r × ι → F}
    (hWitness : IsPolyBasis (Sum.map a (Prod.map id f)) (jacobianMatrix r G R) (Sum.elim z fun v => x v.1 v.2) v) :
    (∀ j, IsPolyBasis f (fun b => stableLead z (R b)) (x j) fun s l => v (.inr (j, s)) (.inr (j, l))) ∧
      ∀ I : Fin r → σ → ι, ∏ j, restrictedTuple (fun s l => v (.inr (j, s)) (.inr (j, l))) (I j) =
        restrictedTuple v (Sum.map a fun t => (t.1, I t.1 t.2)) := by
  have h0 : ∀ q s, v (.inr q) (.inl (a s)) = 0 := fun q s => (hWitness.dual _ (.inl s)).trans (by simp)
  have h1 := fun q => (line_tangent_compatible hz (h0 q) (hWitness.tangent _)).2
  refine ⟨fun j => ⟨fun s t => (hWitness.dual _ (.inr (j, t))).trans (by simp), fun s => h1 _ j⟩, fun I => ?_⟩
  have h2 : (Matrix.of fun s t => v s (Sum.map a (fun t => (t.1, I t.1 t.2)) t)) = Matrix.fromBlocks 1
      (.of fun s t => v (.inl s) (.inr (t.1, I t.1 t.2))) 0
      ((Matrix.blockDiagonal fun j => .of fun s t => v (.inr (j, s)) (.inr (j, I j t))).submatrix
        (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext (s | ⟨j, s⟩) (t | ⟨j', t⟩)
    · exact (hWitness.dual _ (.inl t)).trans (by simp [Matrix.one_apply])
    · rfl
    · exact h0 _ t
    · change v (.inr (j, s)) (.inr (j', I j' t)) = if j = j' then v (.inr (j, s)) (.inr (j, I j t)) else 0
      split_ifs with hj
      · rw [hj]
      · exact congrFun ((hx j').unique _ (fun t => (hWitness.dual _ (.inr (j', t))).trans (by simp [hj])) (h1 _ j')) _
  rw [restrictedTuple, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  rfl

end System

theorem relation_or_minor_height_bound (h : EliminationBound e C) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, Small2 (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, Small2 Sum.isLeft n (R b))
    (hz : HasFiniteDegreeSteps a G z) {x : Fin r → ι → F} (hx : ∀ j, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ Small2 glue2 (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (stableLead (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, IsPolyBasis f (fun b => stableLead z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (restrictedTuple (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) +
          C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hβ : (glue2 : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = glue2 := by ext1 (s | s) <;> rfl
  refine (relation_or_block_minor_bound (n := n) h glue2 (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (nondegenerate_combined_system hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact small_rename_of_injective (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt inl_mem_range_sumMap_iff.2 hl))
    · exact small_rename_of_injective (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inr_mem_range_iff.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aeval_specialize3, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, hWitness, hI⟩
    obtain ⟨h1, h2⟩ := tangent_frame_split_minor_product hz hx hWitness
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact logHeight_le_of_entries_subset fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [restrictedTuple, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have hHeightNone : blockLogHeight glue2 (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        logHeight_le_of_entries_subset (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have hHeightSome : ∀ j, blockLogHeight glue2 (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        logHeight_le_of_entries_subset (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => hHeightNone).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => hHeightSome j).trans_eq (by simp)
      · exact hHeightSome j

end Bound3
