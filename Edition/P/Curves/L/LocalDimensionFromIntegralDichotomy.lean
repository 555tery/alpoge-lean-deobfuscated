/- Reading edition
Combines the integral dichotomy with local kernel data and curve pairing hypotheses to
establish the local dimension result.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem local_dimension_of_integral_dichotomy : LocalDimensionOfIntegralDichotomy := by
  intro standard valuationCriterion2 parts slot_optional_label_card_le pairing_curve_input k K _ _ _ _ hAux10 hF3 Q hQ hQNeTop
  classical
  obtain ⟨u, hu⟩ : ∃ u : K, u ∉ Q := by
    by_contra hc
    push Not at hc
    exact hQNeTop (eq_top_iff.mpr fun x _ => hc x)
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ Q.zero_mem)
  have hLocalAux4 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  have hTrans3 : Transcendental k u⁻¹ := by
    intro halg
    exact hu (((slot_optional_label_card_le k K hAux10).2.1 u).mpr (IsAlgebraic.inv_iff.mp halg) Q hQ)
  obtain ⟨hcov, hsub, hsup, -, -⟩ := standard k K hAux10 u⁻¹ hTrans3
  set t : K := u⁻¹ with ht
  set A := integralClosureAdjoin k t with hA
  set B := integralClosureAdjoin k t⁻¹ with hB
  have hRelation6 : (A : Set K) ⊆ Q := (hsub Q hQ).mpr hLocalAux4
  have hCover3 := hcov.1
  have hDedekind : IsDedekindDomain A.toSubring := hCover3.isDedekind
  have hFractionRing : IsFractionRing A.toSubring K := hCover3.fraction
  have truncatedSupportFiber : FiniteDimensional k (H A B) := (pairing_curve_input k K hAux10 hF3 t hTrans3).1
  have hParts : ∀ j : ℕ, ∃ f : K, f - u ^ (j + 1) ∈ Q ∧
      ∀ W : ValuationSubring K, W ≠ Q → (A : Set K) ⊆ W → f ∈ W := by
    intro j
    obtain ⟨f, hf1, hf2⟩ := parts K A.toSubring hDedekind hFractionRing {Q} (fun _ => u ^ (j + 1)) 1
      (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact hRelation6)
    refine ⟨f, by simpa using hf1 Q (Finset.mem_singleton_self Q), fun W hW hAAux4 => ?_⟩
    exact hf2 W (by simpa using hW) hAAux4
  choose f hQAux5 hResult3 using hParts
  have hOverBase : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → Over k W :=
    fun W hW c => hW (A.algebraMap_mem c)
  have hmem : ∀ j : ℕ, f j ∈ A ⊔ B := by
    intro j
    refine (hsup (f j)).mpr ⟨j + 1, ?_⟩
    have := (valuationCriterion2 K A.toSubring hDedekind hFractionRing).1 A.toSubring le_rfl (t ^ (j + 1) * f j) ?_
    · exact this
    intro W hW
    by_cases hW3 : W = Q
    · subst hW3
      have h1 : t ^ (j + 1) * f j = t ^ (j + 1) * (f j - u ^ (j + 1)) + 1 := by
        rw [ht, mul_sub, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hu0)]; ring
      rw [h1]
      exact W.add_mem _ _ (W.mul_mem _ _ (W.pow_mem hLocalAux4 _) (hQAux5 j)) W.one_mem
    · have htMemW : t ∈ W := (hsub W (hOverBase W hW)).mp hW
      exact W.mul_mem _ _ (W.pow_mem htMemW _) (hResult3 j W hW3 hW)
  let v : Fin (Module.finrank k (H A B) + 1) → H A B := fun i =>
    Submodule.Quotient.mk ⟨f i, hmem i⟩
  have hOneLe : ¬ LinearIndependent k v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg0, i0, hiBound3⟩ := Fintype.not_linearIndependent_iff.mp hOneLe
  set s : K := ∑ i, g i • f i with hs
  have hsN : s ∈ A.toSubmodule ⊔ B.toSubmodule := by
    have hq : Submodule.Quotient.mk (p := (A.toSubmodule ⊔ B.toSubmodule).submoduleOf
        (A ⊔ B).toSubmodule) (∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule)) = 0 := by
      rw [← Submodule.mkQ_apply, map_sum, ← hg0]
      simp only [map_smul, Submodule.mkQ_apply, v]
    have := (Submodule.Quotient.mk_eq_zero _).mp hq
    change ((∑ i, g i • (⟨f i, hmem i⟩ : (A ⊔ B).toSubmodule) : (A ⊔ B).toSubmodule) : K) ∈
      A.toSubmodule ⊔ B.toSubmodule at this
    simpa [hs, Submodule.coe_sum] using this
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hsN
  have hAbsLe : a ∈ A := ha
  have hbBound : b ∈ B := hb
  refine ⟨b, ?_, ?_⟩
  ·
    intro hqAux5
    have hsAux4 : s ∈ Q := by rw [← hab]; exact Q.add_mem _ _ (hRelation6 hAbsLe) hqAux5
    have hdiff : s - ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      rw [hs, ← Finset.sum_sub_distrib]
      refine Q.sum_mem fun i _ => ?_
      rw [← smul_sub, Algebra.smul_def]
      exact Q.mul_mem _ _ (hQ _) (hQAux5 i)
    have hpQ : ∑ i, g i • u ^ ((i : ℕ) + 1) ∈ Q := by
      have := sub_mem hsAux4 hdiff
      simpa using this
    have hNonzero : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [hiBound3]⟩
    set m := (Finset.univ.filter fun i => g i ≠ 0).max' hNonzero with hm
    have hValueNeZero4 : g m ≠ 0 := by
      have := (Finset.univ.filter fun i => g i ≠ 0).max'_mem hNonzero
      simpa [hm] using this
    have hvu : 1 < Q.valuation u := by
      rw [← not_le, Q.valuation_le_one_iff]; exact hu
    have hvc : ∀ c : k, c ≠ 0 → Q.valuation (algebraMap k K c) = 1 := by
      intro c hc
      have hx : algebraMap k K c ≠ 0 := by simpa using hc
      apply le_antisymm ((Q.valuation_le_one_iff _).mpr (hQ c))
      have h2 := (Q.valuation_le_one_iff _).mpr (hQ c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))).mp h2
    have hPointwise : ∀ i, g i ≠ 0 →
        Q.valuation (g i • u ^ ((i : ℕ) + 1)) = Q.valuation u ^ ((i : ℕ) + 1) := by
      intro i hi
      rw [Algebra.smul_def, map_mul, hvc _ hi, one_mul, map_pow]
    have hNz2 : Q.valuation u ≠ 0 := (Valuation.ne_zero_iff _).mpr hu0
    have hsum := Valuation.map_sum_eq_of_lt (v := Q.valuation) (s := Finset.univ)
      (f := fun i => g i • u ^ ((i : ℕ) + 1)) (Finset.mem_univ m) (by
        intro i hi
        have hMapAux4 : i ≠ m := by simpa using hi
        rw [hPointwise m hValueNeZero4]
        by_cases hgi : g i = 0
        · rw [hgi, zero_smul, map_zero]
          exact zero_lt_iff.mpr (pow_ne_zero _ hNz2)
        · rw [hPointwise i hgi]
          have hle : i ≤ m := Finset.le_max' _ i (by simp [hgi])
          have hlt : (i : ℕ) < m := lt_of_le_of_ne hle (fun h => hMapAux4 (Fin.ext h))
          exact pow_lt_pow_right₀ hvu (by omega))
    have := (Q.valuation_le_one_iff _).mpr hpQ
    rw [hsum] at this
    rw [hPointwise m hValueNeZero4] at this
    exact absurd this (not_le.mpr (one_lt_pow₀ hvu (by omega)))
  · intro Q' hQ' hOver5
    rcases hcov.2.2 Q' hOver5 with hA' | hB'
    · have hs' : s ∈ Q' := by
        rw [hs]
        refine Q'.sum_mem fun i _ => ?_
        rw [Algebra.smul_def]
        exact Q'.mul_mem _ _ (hOver5 _) (hResult3 i Q' hQ' hA')
      have : b = s - a := by rw [← hab]; ring
      rw [this]
      exact sub_mem hs' (hA' hAbsLe)
    · exact hB' hbBound

end ArithmeticCore.SmoothCurveData
