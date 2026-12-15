/- Reading edition
Embeds a system of implicit polynomial equations and a matrix with an invertible minor
into an augmented coordinate system with a nonvanishing Jacobian determinant, proving the
corresponding reduction theorem.
-/

module
public import P.Vojta.T.TangentFrameRelationTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix Height
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

namespace ImplicitSystemReduction

lemma small_rename_of_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : Small2 X b p) : Small2 X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma small_var_sub_one {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    Small2 X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra hNonzero
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNonzero
      simp [coeff_X, coeff_one, Ne.symm hNonzero.1, Ne.symm hNonzero.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc coeffNatAbsSum5 (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma pderiv_rename_eq_zero_of_not_mem_range4 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma sum_aeval_pderiv_rename_mul {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderiv_rename_eq_zero_of_not_mem_range4 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def trivialAbelianVariety (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def implicitVariableEmbedding (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def jacobianMatrix (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (implicitVariableEmbedding l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def identityMatrixWithZeroAugmentation [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma implicit_variable_embedding_injective (l : ι) : Function.Injective (implicitVariableEmbedding (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [implicitVariableEmbedding]

lemma ext_point_comp_embed_eq (x : ι → ℚ) (I : β → ι) (l : ι) :
    trivialAbelianVariety x I ∘ implicitVariableEmbedding l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma aeval_dependent_jacobian_det_ne_zero2 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (trivialAbelianVariety x I) (ArithmeticCore.V.FourPointHypotheses.jacobian5 (jacobianMatrix P)) ≠ 0 := by
  have hdiag : (aeval (trivialAbelianVariety x I)).mapMatrix (of fun i j => pderiv (.inr j) (jacobianMatrix P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, jacobianMatrix, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = implicitVariableEmbedding l none from rfl,
          pderiv_rename (implicit_variable_embedding_injective l), aeval_rename, ext_point_comp_embed_eq]
      · have hNonzero : ∀ o, implicitVariableEmbedding (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [implicitVariableEmbedding]
        simp [jacobianMatrix, pderiv_rename_eq_zero_of_not_mem_range4 hNonzero, hl]
    · have hNonzero : ∀ o, implicitVariableEmbedding (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [implicitVariableEmbedding] at ho
      simp [jacobianMatrix, pderiv_rename_eq_zero_of_not_mem_range4 hNonzero]
    · simp [jacobianMatrix]
    · simp [jacobianMatrix]
  rw [ArithmeticCore.V.FourPointHypotheses.jacobian5, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma solve_dep_by_submatrix_inv [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (hDetNe40 : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (scalar6 : ℚ) (D : β → ℚ)
    (h : ∀ b, scalar6 * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    scalar6 * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have hAddBound2 : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetNe40)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hAddBound2 a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc scalar6 * (M * U) a l + D a = ∑ b, M a b * (scalar6 * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end ImplicitSystemReduction

open ImplicitSystemReduction in
theorem implicit_system_reduction : ImplicitSystemReduction := by
  classical
  intro hReductionInput2 hAnalytic4 hTypes a X L m J ι β _ _ _ x U I P ha hLimitEq hι hX hIndexJ hx hhx hI hDetNe40 hP hT hG
  obtain ⟨hGOne, hGSq⟩ := hAnalytic4
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hJPos : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) hlog) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : DeterminantDecayBound x (emptyRowMatrix ι) (emptyRowMatrix ι) (J / a) :=
      hGOne ι ι Empty Empty β Empty x id (emptyRowMatrix ι) U (emptyRowMatrix ι) (emptyRowMatrix ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (hGSq ι Empty x (emptyRowMatrix ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos hJPos (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with hMDef
  have hM : M.det ≠ 0 := by
    rw [hMDef, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hDetNe40
  have hSubobject : One.HasHeightGap (trivialAbelianVariety x I) (identityMatrixWithZeroAugmentation (M * U)) (J / a) := by
    refine (hGSq (β ⊕ (ι ⊕ Unit)) β (trivialAbelianVariety x I) (identityMatrixWithZeroAugmentation (M * U)) (J / a)).2 ?_
    exact hGOne ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (trivialAbelianVariety x I) (Sum.inr ∘ Sum.inl) (emptyRowMatrix ι) U
      (emptyRowMatrix _) (identityMatrixWithZeroAugmentation (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [identityMatrixWithZeroAugmentation]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.towerExponent (2 * a + 1) a L) m _
    (hReductionInput2 (2 * a + 1) a L m ha hLimitEq) β (ι ⊕ Unit) X (jacobianMatrix P) (trivialAbelianVariety x I) (identityMatrixWithZeroAugmentation (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aeval_dependent_jacobian_det_ne_zero2 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [identityMatrixWithZeroAugmentation]) ?_ hT ?_ hSubobject
  · rintro (l | ⟨⟩)
    · refine ⟨small_rename_of_injective (implicit_variable_embedding_injective l) (hP l).1, ?_⟩
      simp only [jacobianMatrix, Sum.elim_inl]
      rw [aeval_rename, ext_point_comp_embed_eq]
      exact (hP l).2.1
    · exact ⟨small_var_sub_one _ hX Nat.one_le_two_pow, by simp [jacobianMatrix, trivialAbelianVariety]⟩
  · rintro (b | l | ⟨⟩) <;> simp [trivialAbelianVariety, hx]
  · rintro b (l | ⟨⟩)
    · simp only [jacobianMatrix, Sum.elim_inl]
      rw [sum_aeval_pderiv_rename_mul (implicit_variable_embedding_injective l), ext_point_comp_embed_eq, Fintype.sum_option]
      simp only [implicitVariableEmbedding, Option.elim_none, Option.elim_some, identityMatrixWithZeroAugmentation, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact solve_dep_by_submatrix_inv U I hDetNe40 l _ _ (hP l).2.2.2 b
    · simp [jacobianMatrix, pderiv_X, identityMatrixWithZeroAugmentation, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, trivialAbelianVariety, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end ArithmeticCore.V.AtlasAssembly
