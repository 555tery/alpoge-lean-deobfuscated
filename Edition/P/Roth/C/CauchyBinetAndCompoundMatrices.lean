/- Reading edition
Proves the Cauchy–Binet formula by grouping injective index maps by their ranges, then
derives multiplicativity of compound matrices and their action on wedges.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem constant_family_strict_mono (I : Fin (n.choose s)) : StrictMono (fixedCardSubsetEnumeration n s I) := by
  unfold fixedCardSubsetEnumeration
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem range_constant_family (I : Fin (n.choose s)) :
    Set.range (fixedCardSubsetEnumeration n s I) = (((subsetEquivFin n s).symm I).1 : Set (Fin n)) := by
  unfold fixedCardSubsetEnumeration
  exact Finset.range_orderEmbOfFin _ _

theorem det_mul_eq_sum_prod_mul_det_submatrix (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem det_submatrix_eq_zero_of_not_injective (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hIndicesNe⟩ := h
  exact det_zero_of_row_eq hIndicesNe (by funext k; simp [hij])

theorem sum_perm_prod_mul_det_eq_mul_minors (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem constant_family_comp_perm_injective :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => fixedCardSubsetEnumeration n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (fixedCardSubsetEnumeration n s I) = Set.range (fixedCardSubsetEnumeration n s J) := by
    rw [← σ.surjective.range_comp (fixedCardSubsetEnumeration n s I), ← τ.surjective.range_comp (fixedCardSubsetEnumeration n s J), h]
  have hIJ : I = J := by
    apply (subsetEquivFin n s).symm.injective
    rw [range_constant_family, range_constant_family] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((constant_family_strict_mono I).injective hi)
  subst hst
  rfl

theorem exists_constant_family_comp_perm {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), fixedCardSubsetEnumeration n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (subsetEquivFin n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, fixedCardSubsetEnumeration n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (fixedCardSubsetEnumeration n s I) := by
      rw [range_constant_family, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem det_mul_eq_sum_mul_minors (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (fixedCardSubsetEnumeration n s I)).det * (B.submatrix (fixedCardSubsetEnumeration n s I) id).det := by
  rw [det_mul_eq_sum_prod_mul_det_submatrix]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (fixedCardSubsetEnumeration n s I)).det * (B.submatrix (fixedCardSubsetEnumeration n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((fixedCardSubsetEnumeration n s I ∘ σ) i)) * (B.submatrix (fixedCardSubsetEnumeration n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← sum_perm_prod_mul_det_eq_mul_minors A B (fixedCardSubsetEnumeration n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((fixedCardSubsetEnumeration n s p.1 ∘ p.2) i)) * (B.submatrix (fixedCardSubsetEnumeration n s p.1 ∘
              p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ constant_family_comp_perm_injective _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := exists_constant_family_comp_perm hi
          exact absurd ⟨p, hp⟩ hr
        · rw [det_submatrix_eq_zero_of_not_injective B hi, mul_zero]

theorem compound_matrix_mul (M N : Matrix (Fin n) (Fin n) R) :
    exteriorPowerMatrix s (M * N) = exteriorPowerMatrix s M * exteriorPowerMatrix s N := by
  ext I J
  simp only [exteriorPowerMatrix, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, det_mul_eq_sum_mul_minors]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem compound_matrix_one : exteriorPowerMatrix s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [exteriorPowerMatrix]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (fixedCardSubsetEnumeration n s I) (fixedCardSubsetEnumeration n s I) = 1 := by
      ext a b
      simp [one_apply, (constant_family_strict_mono I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (fixedCardSubsetEnumeration n s I) ⊆ Set.range (fixedCardSubsetEnumeration n s J) := by
      intro hs
      rw [range_constant_family, range_constant_family, Finset.coe_subset] at hs
      apply h
      apply (subsetEquivFin n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((subsetEquivFin n s).symm J).2.trans ((subsetEquivFin n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem wedge_mul_vec (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    wedge2 (fun b => M *ᵥ u b) = exteriorPowerMatrix s M *ᵥ wedge2 u := by
  funext I
  have key : wedge2 (fun b => M *ᵥ u b) I =
      (M.submatrix (fixedCardSubsetEnumeration n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [wedge2]
    congr 1
  rw [key, det_mul_eq_sum_mul_minors]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [exteriorPowerMatrix, wedge2, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem compound_matrix_identities : CompoundMatrixIdentities := fun _ _ _ _ M N =>
  ⟨compound_matrix_mul M N, compound_matrix_one, fun u => wedge_mul_vec M u⟩

end ArithmeticCore.Roth2.Subspace2
