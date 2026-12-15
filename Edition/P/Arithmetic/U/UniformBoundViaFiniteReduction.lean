/- Reading edition
Transfers system height inequalities across coordinate and block equivalences, then
packages per-system bounds over canonical finite index types into uniform explicit
parameters.
-/

import P.Arithmetic.F.FrameReductionForTangentHeights
import P.Vojta.U.UniformBoundsByFiniteSystemReindexing

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open HeightFunctions StatementData NumberField Height MvPolynomial Module V V.CenteredGaussianCombinations

open Classical in
private theorem system_bound_of_equiv {S T : System} (sigmaAux : S.σ ≃ T.σ) (indexMap : S.ν ≃ T.ν)
    (eB : Set.range S.β ≃ T.B) (hβ : ∀ l, T.β (Equiv.sumCongr sigmaAux indexMap l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (indexMap i) = rename (Equiv.sumCongr sigmaAux indexMap) (S.ρ i)) {Λ : Set (S.σ ⊕ S.ν)}
    {Λ' : Set (T.σ ⊕ T.ν)} (hΛ : ∀ l, Equiv.sumCongr sigmaAux indexMap l ∈ Λ' ↔ l ∈ Λ) {𝒟 : Set ℕ} {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {e : ℕ} {C : ℕ → ℝ}
    (hT : ∀ (F : Type) [Field F] [NumberField F] (x : T.σ ⊕ T.ν → F) (v : T.σ → T.σ ⊕ T.ν → F),
      finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ', x l ≠ 0) → T.satisfiesStageHypotheses x v → T.Exceptional2 e x ∨
        weightedMinorHeight2 T Λ' x v ≤ ∑ s, blockLogHeight T.β x (T.β (.inl s)) + ε * ∑ k, blockLogHeight T.β x k +
          blockRadical T.β Λ' x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|))
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (hd : finrank ℚ F ∈ 𝒟) (hx : ∀ l ∈ Λ, x l ≠ 0) (hyp : S.satisfiesStageHypotheses x v) : S.Exceptional2 e x ∨
      weightedMinorHeight2 S Λ x v ≤ ∑ s, blockLogHeight S.β x (S.β (.inl s)) + ε * ∑ k, blockLogHeight S.β x k +
        blockRadical S.β Λ x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|) := by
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
  obtain ⟨h0, hDetAux4, hDual, htan⟩ := hyp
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
  have hLambdaAux6 : ∀ l ∈ Λ', x' l ≠ 0 := by
    intro l hl
    rw [hx', Function.comp_apply]
    exact hx _ ((hΛ _).mp (by rwa [Equiv.apply_symm_apply]))
  rcases hT F x' v' hd hLambdaAux6 hxScale with ⟨H, hNonzero, hs, hz⟩ | hle
  · left
    have hL : ∀ t, extendWeightsByZero S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (sigmaAux.symm t))) 1 := by
      intro t
      funext b
      rw [extend_weights_by_zero_apply, hRightAux]
      by_cases hb : b ∈ Set.range S.β
      · simp only [hb, ↓reduceDIte, Pi.single_apply, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · have hNonzero : b ≠ S.β (.inl (sigmaAux.symm t)) := fun h => hb (h ▸ Set.mem_range_self _)
        simp only [hb, ↓reduceDIte, Pi.single_apply, hNonzero, ↓reduceIte]
    refine ⟨rename sigmaAux.symm H, fun h => hNonzero (rename_injective _ sigmaAux.symm.injective (by rw [h, map_zero])),
      small_rename_of_weight_map sigmaAux.symm (extendWeightsByZero S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ sigmaAux.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', hSymmInl]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → T.β ∘ (E ∘ I ∘ sigmaAux.symm) = T.β ∘ Sum.inl := by
      intro I hI
      funext t
      have h1 := congrFun hI (sigmaAux.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, hRightAux]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : T.σ → T.σ ⊕ T.ν, T.β ∘ I = T.β ∘ Sum.inl → S.β ∘ (E.symm ∘ I ∘ sigmaAux) = S.β ∘ Sum.inl := by
      intro I hI
      funext s
      have h1 := congrFun hI (sigmaAux s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I (sigmaAux s)), hEntry6] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} ≃
        {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) // T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} :=
      { toFun := fun p => ⟨(E ∘ p.1.1 ∘ sigmaAux.symm, E ∘ p.1.2 ∘ sigmaAux.symm), hJ1 _ p.2.1, hJ1 _ p.2.2⟩
        invFun := fun p => ⟨(E.symm ∘ p.1.1 ∘ sigmaAux, E.symm ∘ p.1.2 ∘ sigmaAux), hJ2 _ p.2.1, hJ2 _ p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (funext fun s => by simp) (funext fun s => by simp))
        right_inv := fun p => Subtype.ext (Prod.ext (funext fun t => by simp) (funext fun t => by simp)) }
    have hDet3 : (fun p : {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) //
        T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} => weightedMinor Λ' x' v' p.1.1 p.1.2) ∘ J =
        fun p => weightedMinor Λ x v p.1.1 p.1.2 := by
      funext p
      simp only [Function.comp_apply, J, Equiv.coe_fn_mk]
      unfold weightedMinor
      congr 1
      · rw [← Matrix.det_submatrix_equiv_self sigmaAux.symm (Matrix.of fun s t => v s (p.1.1 t))]
        congr 1
        ext s t
        simp [hv']
      · refine (Finset.prod_congr rfl fun t _ => ?_).trans (Equiv.prod_comp sigmaAux.symm
          fun s => if p.1.1 s ∈ Λ then x (p.1.2 s) / x (p.1.1 s) else 1)
        simp only [Function.comp_apply, hΛ, hx', Equiv.symm_apply_apply]
    have hDecomp3 : weightedMinorHeight2 S Λ x v = weightedMinorHeight2 T Λ' x' v' := by
      unfold weightedMinorHeight2
      rw [← hDet3, logHeight_comp_equiv]
    have hUpperEstimate : blockRadical T.β Λ' x' = blockRadical S.β Λ x := by
      unfold blockRadical
      refine finsum_congr fun w => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E.symm l, (hΛ _).mp (by rwa [Equiv.apply_symm_apply]), E.symm l', ?_, by simpa [hx'] using hw⟩
        rw [hβ' l', hβ' l] at hb
        simpa using congrArg Subtype.val (eB.injective hb)
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E l, (hΛ l).mpr hl, E l', ?_, by simpa [hx'] using hw⟩
        rw [hβ, hβ]
        simp only [hb]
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
    rw [hDecomp3, ← hUpperEstimate]
    refine hle.trans ?_
    rw [hPAux3]
    have h3 := mul_le_mul_of_nonneg_left hCancelSum hε
    linarith

theorem uniform_bound_of_system_bounds : weightedBoundFromStageBounds := by
  classical
  intro 𝒟 a b h
  have key : ∀ (n r c m : ℕ) (p : (Fin r ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin r ⊕ Fin c) ℤ))
      (hp : p ∈ smallSystemData n r c m) (Λ : Finset (Fin r ⊕ Fin c)),
      conditionalStageHeightBound (System.ofSmallData p hp) (Λ : Set (Fin r ⊕ Fin c)) 𝒟 a b (1 / ((n : ℝ) + 1)) fun _ _ _ => True :=
    fun n r c m p hp Λ => h _ _ _ (by positivity)
  unfold conditionalStageHeightBound at key
  choose E Cb hChartInv using key
  obtain ⟨hIdentity5, heAux2⟩ : ∃ hIdentity5 : ℕ → ℕ, ∀ n r c m p hp Λ, r ≤ n → c ≤ n → m ≤ n → E n r c m p hp Λ ≤ hIdentity5 n := by
    refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_small_system_data n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        E n r c m q.1 ((finite_small_system_data n r c m).mem_toFinset.mp q.2) Λ, fun n r c m p hp Λ hr hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (finite_small_system_data n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), E n r c m q.1 ((finite_small_system_data n r c m).mem_toFinset.mp q.2) Λ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨p, (finite_small_system_data n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => E n r c m p hp Λ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Λ)
  obtain ⟨natSmulCancels, hnLarge⟩ : ∃ natSmulCancels : ℕ → ℕ → ℕ, ∀ n r c m p hp Λ d, r ≤ n → c ≤ n → m ≤ n →
      Cb n r c m p hp Λ d ≤ (natSmulCancels n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (finite_small_system_data n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        |Cb n r c m q.1 ((finite_small_system_data n r c m).mem_toFinset.mp q.2) Λ d|⌉₊,
      fun n r c m p hp Λ d hr hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (finite_small_system_data n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), |Cb n r c m q.1 ((finite_small_system_data n r c m).mem_toFinset.mp q.2) Λ d|)
      (fun _ _ => by positivity) (Finset.mem_attach _ ⟨p, (finite_small_system_data n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => |Cb n r c m p hp Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ Λ)
  refine ⟨hIdentity5, natSmulCancels, ?_⟩
  intro n σ ν L _ _ _ _ _ _ β ρ Λ _ hcard hUpper F _ _ x v hd hx h0 hDetAux4 hDual htan
  let S : System :=
    { σ := σ, ν := ν, B := L, β := β, ρ := ρ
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
    rw [smallSystemData, Set.mem_ofPred_eq]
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
    · have hj' : (eB.symm j).1 ≠ β l := fun h1 => hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
      simp only [hj, hj', ↓reduceIte]
  let sumIndices : Finset (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) :=
    Finset.univ.filter fun l => (Equiv.sumCongr sigmaAux indexMap).symm l ∈ Λ
  have hΛ : ∀ l, Equiv.sumCongr sigmaAux indexMap l ∈ (sumIndices : Set _) ↔ l ∈ Λ := fun l => by
    simp only [sumIndices, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have hS := system_bound_of_equiv (S := S) (T := System.ofSmallData (β', ρ') hp) sigmaAux indexMap eB
    (fun l => (hβ' (Equiv.sumCongr sigmaAux indexMap l)).trans
      (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
    (fun i => (hRhoBound2 (indexMap i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply indexMap i))))
    hΛ (by positivity) (fun F _ _ x v hd hx hyp => (hChartInv n _ _ _ (β', ρ') hp sumIndices F x v hd hx hyp trivial))
    F x v hd hx ⟨h0, hDetAux4, hDual, htan⟩
  rcases hS with ⟨H, hNonzero, hs, hz⟩ | hle
  · exact Or.inl ⟨H, hNonzero, small_mono9 (heAux2 n _ _ _ _ hp sumIndices (by omega) (by omega) hm) hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hC := hnLarge n _ _ _ _ hp sumIndices (finrank ℚ F) (by omega) (by omega) hm
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have hL := Real.log_nonneg hD
    have hAtZero : 0 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC hAtZero
    push_cast
    dsimp only [S]
    linarith

end ArithmeticCore.WeightedCopyFamily
