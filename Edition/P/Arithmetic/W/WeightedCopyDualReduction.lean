/- Reading edition
Reindexes the free coordinates of a sum-product state through an equivalence with Fin,
comparing determinants and ratio products to reduce weighted copy families to the
dual-basis setting.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open Height

namespace WeightedCopyReduction

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem exists_fin_equiv_with_zero {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem sum_filter_right_eq_subtype (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem coord_eq_dual_sum (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (hRestrict2 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v hWitness).2 (Sum.inr t) rfl
  rw [sum_filter_right_eq_subtype] at h
  simpa using h

theorem dual_right_left_eq_zero (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (hRestrict2 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v hWitness).1 _ a.2 rfl _ rfl

theorem exists_free_coord_ne_zero (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [coord_eq_dual_sum hRestrict2 S hWitness t]
  simp [h]

theorem dual_free_eq_ite (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (hWitness : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(hWitness _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem linearIndependent_cons_dual (S : NonsingularRelationSystem Sum.isLeft (Sum.elim c z) n) (hWitness : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hRealization : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, dual_free_eq_ite S hWitness s] using h
  have hg0 : g 0 = 0 := by
    have h := hRealization 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := hRealization k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def freeCoordsEquiv (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def replaceFreeCoords (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (freeCoordsEquiv D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem freeEquiv_symm_inl (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((freeCoordsEquiv D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem freeEquiv_symm_inr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((freeCoordsEquiv D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem extend_symm_inl (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : replaceFreeCoords D s I ((freeCoordsEquiv D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [replaceFreeCoords]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem extend_symm_inr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    replaceFreeCoords D s I ((freeCoordsEquiv D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [replaceFreeCoords]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem isLeft_comp_extend (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ replaceFreeCoords D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem det_extend_eq_det_free (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (replaceFreeCoords S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (freeCoordsEquiv S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (replaceFreeCoords S.D s I b)).submatrix
    (freeCoordsEquiv S.D s).symm (freeCoordsEquiv S.D s).symm with hM
  have hSumHeight2 : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, freeEquiv_symm_inl, extend_symm_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(hWitness _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, freeEquiv_symm_inr, extend_symm_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact dual_right_left_eq_zero hRestrict2 S hWitness (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, freeEquiv_symm_inr, extend_symm_inr,
        Matrix.fromBlocks_apply₂₂]
  rw [hSumHeight2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem prod_ratio_extend_eq (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if replaceFreeCoords D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (replaceFreeCoords D s J b) / Sum.elim c z (replaceFreeCoords D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (freeCoordsEquiv D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [extend_symm_inl, extend_symm_inr]

theorem det_cons_eq_mul_det (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) a
        (I b)).det = z (s 0) * (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    Matrix.of (Fin.cons (fun b => z (s b)) fun j b => if j.succ = b then 1 else 0) with hA
  have hmul : (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr :
      Fin (q + 1) → τ → F) a (I b)) = A * Matrix.of fun a b => v (Sum.inr (s a)) (Sum.inr (I b)) := by
    ext a b
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [hA, Matrix.of_apply, Fin.cons_zero]
      rw [coord_eq_dual_sum hRestrict2 S hWitness (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have hDetAux4 : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, hDetAux4]

theorem weighted_copy_eq_mul (hRestrict2 : VerticalTangentProperties) (S : NonsingularRelationSystem Sum.isLeft
    (Sum.elim c z) n) (hWitness : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    weightedMinor Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * weightedMinor (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (replaceFreeCoords S.D s I) (replaceFreeCoords S.D s J) := by
  unfold weightedMinor
  rw [det_extend_eq_det_free hRestrict2 S hWitness s I, prod_ratio_extend_eq s I J Λ,
      det_cons_eq_mul_det hRestrict2 S hWitness s I, mul_assoc]

end WeightedCopyReduction

theorem weighted_copy_reduction_holds : WeightedCopyReduction := by
  intro hRestrict2 κ τ F _ _ _ _ _ _ c z n S v Λ hWitness hz
  obtain ⟨t0, hPos12⟩ := WeightedCopyReduction.exists_free_coord_ne_zero hRestrict2 S hWitness hz
  obtain ⟨q, s, hs0⟩ := WeightedCopyReduction.exists_fin_equiv_with_zero t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ hPos12
  refine ⟨q, s, h0, WeightedCopyReduction.linearIndependent_cons_dual S hWitness s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(WeightedCopyReduction.replaceFreeCoords S.D s p.1, WeightedCopyReduction.replaceFreeCoords S.D s p.2),
        WeightedCopyReduction.isLeft_comp_extend s p.1,
      WeightedCopyReduction.isLeft_comp_extend s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold weightedTangentMinorHeight
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact WeightedCopyReduction.weighted_copy_eq_mul hRestrict2 S hWitness s Λ p.1 p.2

end ArithmeticCore.WeightedCopyFamily
