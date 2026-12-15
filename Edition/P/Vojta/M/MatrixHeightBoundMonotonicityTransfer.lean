/- Reading edition
Shows the uniform coordinate bound is monotone in its constants and transfers along system
isomorphisms, then derives the existence of a matrix height bound from a log Jacobian
height bound hypothesis.
-/

module
public import P.Vojta.U.UniformBoundsByFiniteSystemReindexing
public import P.Vojta.M.MatrixHeightUniformCoordinateBounds
public import P.AdditionalResults.J.JacobianMinorHeightBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations

theorem UniformCoordinateBounds.mono {S : System} {d : ℕ} {ε : ℝ} {e e' : ℕ} {C C' : ℝ} (h : UniformCoordinateBounds S d ε e C) (he : e ≤ e')
    (hC : C ≤ C') : UniformCoordinateBounds S d ε e' C' := by
  intro F _ _ hd x v hx
  rcases h F hd x v hx with ⟨H, hNonzero, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNonzero, small_mono9 he hs, hz⟩
  · exact Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl hC)))

theorem UniformCoordinateBounds.of_reindexed_system {S T : System} (sigmaAux : S.σ ≃ T.σ) (indexMap : S.ν ≃ T.ν) (eB : Set.range S.β ≃ T.B)
    (hβ : ∀ l, T.β (Equiv.sumCongr sigmaAux indexMap l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (indexMap i) = rename (Equiv.sumCongr sigmaAux indexMap) (S.ρ i)) {ε : ℝ} (hε : 0 ≤ ε) {d e : ℕ}
    {C : ℝ} (hT : UniformCoordinateBounds T d ε e C) : UniformCoordinateBounds S d ε e C := by
  set E := Equiv.sumCongr sigmaAux indexMap with hE
  have hELocal : ∀ s, E (.inl s) = .inl (sigmaAux s) := fun _ => rfl
  have hSymmInl : ∀ t, E.symm (.inl t) = .inl (sigmaAux.symm t) := fun _ => rfl
  have hSymmInr : ∀ j, E.symm (.inr j) = .inr (indexMap.symm j) := fun _ => rfl
  have hRhoBound2 : ∀ i, T.ρ i = rename E (S.ρ (indexMap.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have hEntry6 : ∀ s, T.β (.inl (sigmaAux s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← hELocal, hβ]
  have hRightAux : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (sigmaAux.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← hEntry6, Equiv.apply_symm_apply]
  intro F _ _ hd x v hx
  obtain ⟨h0, hDetAux4, hDual, htan⟩ := hx
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (sigmaAux.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (indexMap.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [hRhoBound2 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have hxScale : T.satisfiesStageHypotheses x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [hRhoBound2 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix indexMap.symm indexMap.symm := by
        ext i j
        simp [hpd, hSymmInr]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact hDetAux4
    · rw [hv', hSymmInl, hDual]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (sigmaAux.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (indexMap.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (sigmaAux.symm s) l * aeval x (pderiv l (S.ρ (indexMap.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (sigmaAux.symm s) l * aeval x (pderiv l (S.ρ (indexMap.symm i))))
        _ = 0 := htan _ _
  rcases hT F hd x' v' hxScale with ⟨H, hNonzero, hs, hz⟩ | hle
  · left
    have hL : ∀ t, extendWeightsByZero S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (sigmaAux.symm t))) 1 := by
      intro t
      funext b
      rw [extend_weights_by_zero_apply, hRightAux]
      by_cases hb : b ∈ Set.range S.β
      · rw [dif_pos hb, Pi.single_apply, Pi.single_apply]
        simp only [eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · rw [dif_neg hb, Pi.single_apply, if_neg]
        rintro rfl
        exact hb ⟨_, rfl⟩
    refine ⟨rename sigmaAux.symm H, fun h => hNonzero (rename_injective _ sigmaAux.symm.injective (by rw [h, map_zero])),
      small_rename_of_weight_map sigmaAux.symm (extendWeightsByZero S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ sigmaAux.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', hSymmInl]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl},
        T.β ∘ (E ∘ I.1 ∘ sigmaAux.symm) = T.β ∘ Sum.inl := by
      intro I
      funext t
      have h1 := congrFun I.2 (sigmaAux.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, hRightAux]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl},
        S.β ∘ (E.symm ∘ I.1 ∘ sigmaAux) = S.β ∘ Sum.inl := by
      intro I
      funext s
      have h1 := congrFun I.2 (sigmaAux s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I.1 (sigmaAux s)), hEntry6] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} ≃
        {I : T.σ → T.σ ⊕ T.ν // T.β ∘ I = T.β ∘ Sum.inl} :=
      { toFun := fun I => ⟨E ∘ I.1 ∘ sigmaAux.symm, hJ1 I⟩
        invFun := fun I => ⟨E.symm ∘ I.1 ∘ sigmaAux, hJ2 I⟩
        left_inv := fun I => Subtype.ext (funext fun s => by simp)
        right_inv := fun I => Subtype.ext (funext fun t => by simp) }
    have hIndexJ : ∀ I, (J I).1 = E ∘ I.1 ∘ sigmaAux.symm := fun _ => rfl
    have hLabelBound : T.restrictedTuple v' ∘ J = S.restrictedTuple v := by
      funext I
      simp only [Function.comp_apply]
      unfold System.restrictedTuple
      rw [← Matrix.det_submatrix_equiv_self sigmaAux.symm (Matrix.of fun s t => v s (I.1 t))]
      congr 1
      ext s t
      simp [hIndexJ, hv']
    have hlh : logHeight (S.restrictedTuple v) = logHeight (T.restrictedTuple v') := by
      rw [← hLabelBound, logHeight_comp_equiv]
    have hUniform2 : ∀ b (hb : b ∈ Set.range S.β), blockLogHeight T.β x' (eB ⟨b, hb⟩) = blockLogHeight S.β x b := by
      intro b hb
      unfold HeightFunctions.blockLogHeight
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have hPAux3 : ∑ t, blockLogHeight T.β x' (T.β (.inl t)) = ∑ s, blockLogHeight S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp sigmaAux]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hEntry6, hUniform2]
    have hCancelSum : ∑ b, blockLogHeight T.β x' b ≤ ∑ b, blockLogHeight S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, blockLogHeight T.β x' (eB r)
          = ∑ r : Set.range S.β, blockLogHeight S.β x r.1 := Finset.sum_congr rfl fun r _ => hUniform2 r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), blockLogHeight S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (blockLogHeight S.β x)).symm
        _ ≤ ∑ b, blockLogHeight S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [hlh]
    refine hle.trans ?_
    unfold rhs
    rw [hPAux3]
    have h3 := mul_le_mul_of_nonneg_left hCancelSum hε
    linarith

theorem matrix_height_bound_exists {d : ℕ} (hLogJac2 : LogJacobianHeightBound3 {d} fun C L => L + C) : ∃ e C, MatrixHeightBound d e C := by
  have key : ∀ (n a c m : ℕ) (p : (Fin a ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin a ⊕ Fin c) ℤ))
      (hp : p ∈ smallSystemData n a c m), ∃ (e : ℕ) (C : ℝ), UniformCoordinateBounds (System.ofSmallData p hp) d (1 / ((n : ℝ) + 1)) e C :=
    fun n a c m p hp => finite_bddAbove hLogJac2 _ (by positivity)
  choose E Cb hChartInv using key
  obtain ⟨hIdentity5, heAux2⟩ : ∃ hIdentity5 : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → E n a c m p hp ≤ hIdentity5 n := by
    refine ⟨fun n => ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_small_system_data n a c m).toFinset.attach,
        E n a c m q.1 ((finite_small_system_data n a c m).mem_toFinset.mp q.2), fun n a c m p hp ha hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (finite_small_system_data n a c m).toFinset =>
      E n a c m q.1 ((finite_small_system_data n a c m).mem_toFinset.mp q.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_attach _ ⟨p, (finite_small_system_data n a c m).mem_toFinset.mpr hp⟩)
  obtain ⟨natSmulCancels, hnLarge⟩ : ∃ natSmulCancels : ℕ → ℕ, ∀ n a c m p hp, a ≤ n → c ≤ n → m ≤ n → Cb n a c m p hp ≤ (natSmulCancels n : ℝ) := by
    refine ⟨fun n => ⌈∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_small_system_data n a c m).toFinset.attach,
        |Cb n a c m q.1 ((finite_small_system_data n a c m).mem_toFinset.mp q.2)|⌉₊,
      fun n a c m p hp ha hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    exact Finset.single_le_sum (f := fun q : (finite_small_system_data n a c m).toFinset =>
      |Cb n a c m q.1 ((finite_small_system_data n a c m).mem_toFinset.mp q.2)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_attach _ ⟨p, (finite_small_system_data n a c m).mem_toFinset.mpr hp⟩)
  refine ⟨hIdentity5, natSmulCancels, ?_⟩
  intro n σ ν B _ _ _ _ _ _ β ρ hcard hUpper F _ _ hd x v h0 hDetAux4 hDual htan
  let S : System :=
    { σ := σ, ν := ν, B := B, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := hUpper i
        unfold HeightFunctions.Small2 at hs
        exact hs.1 }
  obtain ⟨sigmaAux⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨indexMap⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr sigmaAux indexMap).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', hRhoBound2⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr sigmaAux indexMap) (ρ (indexMap.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ smallSystemData n _ _ _ := by
    rw [smallSystemData, Set.mem_setOf_eq]
    intro i
    show HeightFunctions.Small2 β' n (ρ' i)
    rw [hRhoBound2 i]
    refine small_rename_of_weight_map _ (restrictWeights (Set.range β) eB) (fun l => ?_) (hUpper (indexMap.symm i))
    have hb : β' (Equiv.sumCongr sigmaAux indexMap l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [restrict_weights_apply, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · rw [if_neg hj, if_neg]
      intro h1
      exact hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
  have hS : UniformCoordinateBounds S d (1 / ((n : ℝ) + 1)) (E n _ _ _ (β', ρ') hp) (Cb n _ _ _ (β', ρ') hp) :=
    UniformCoordinateBounds.of_reindexed_system (S := S) (T := System.ofSmallData (β', ρ') hp) sigmaAux indexMap eB
      (fun l => (hβ' (Equiv.sumCongr sigmaAux indexMap l)).trans
        (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
      (fun i => (hRhoBound2 (indexMap i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply indexMap i))))
      (by positivity) (hChartInv n _ _ _ (β', ρ') hp)
  have hS' := hS.mono (heAux2 n _ _ _ _ hp (by omega) (by omega) hm)
    (hnLarge n _ _ _ _ hp (by omega) (by omega) hm)
  have hx : S.satisfiesStageHypotheses x v := ⟨h0, hDetAux4, hDual, htan⟩
  exact hS' F hd x v hx

end ArithmeticCore.V.MatrixHeightBoundExists
