/- Reading edition
Proves that when a specialization preserves algebraic independence on the base coordinates
of a regular polynomial system, rational polynomials vanishing at the specialization also
vanish at the source, and packages the resulting locus property.
-/

import P.Arithmetic.C.CountableComplexEmbeddingExtensions
import P.Arithmetic.R.RationalSpecializationAndFiniteRoots

noncomputable section

namespace ArithmeticCore.SearchHeights2.FiniteSpecialisationClassesStep

open MvPolynomial V.SchemeSetting2 RealizationExistenceStep

theorem aeval_eq_zero_of_generic_spec (hC : SignedPolynomialCorrectness) {N : ℕ} {T : List ℕ} {Q : List SearchProcedure2}
    (hTAux : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (hx : SelectedAlgebraicIndependent T x) (hR : HasCoordinateRelations N T Q η)
    (hB : PrefixSpecialises N η x) (g : MvPolynomial (Fin N) ℚ) (hg : aeval (fun i : Fin N => x i) g = 0) :
    aeval (fun i : Fin N => η i) g = 0 := by
  by_contra hw
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have halg : ∀ i < N, IsAlgebraic R₀ (η i) := by
    intro i hi
    by_cases hiAux2 : i ∈ T
    · have h₁ : η i = η (T.get ⟨T.idxOf i, List.idxOf_lt_length_iff.2 hiAux2⟩) := by
        rw [List.idxOf_get]
      have h₂ : η i ∈ R₀ := h₁ ▸ Algebra.subset_adjoin ⟨_, rfl⟩
      exact isAlgebraic_algebraMap (R := R₀) (A := ℂ) ⟨η i, h₂⟩
    · exact isAlgebraic_adjoin_of_simpleRootBound hC T η _ _ ((hR i hi).resolve_left hiAux2)
  have hS : ∀ g : MvPolynomial (Fin N) ℚ,
      aeval (fun i : Fin N => η i) g ∈ Subalgebra.algebraicClosure R₀ ℂ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℚ R₀ ℂ]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp =>
      simpa using mul_mem hp ((Subalgebra.mem_algebraicClosure R₀ ℂ).2 (halg j j.2))
  obtain ⟨q, hqPos2, hq⟩ := ((Subalgebra.mem_algebraicClosure R₀ ℂ).1 (hS g)).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hsurj : ∀ c : R₀, ∃ h : MvPolynomial (Fin T.length) ℚ,
      aeval (fun l => η (T.get l)) h = c := by
    intro c
    have h₂ : (c : ℂ) ∈ (aeval fun l : Fin T.length => η (T.get l) :
        MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] ℂ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h, hh⟩
  choose G hG using hsurj
  let ι : Fin T.length → Fin N := fun l => ⟨T.get l, hTAux _ (List.get_mem _ _)⟩
  let H : MvPolynomial (Fin N) ℚ :=
    ∑ j ∈ Finset.range (q.natDegree + 1), rename ι (G (q.coeff j)) * g ^ j
  have hG' : ∀ c, aeval ((fun i : Fin N => η i) ∘ ι) (G c) = c := hG
  have hH : aeval (fun i : Fin N => η i) H = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hq
    simp only [H, map_sum, map_mul, map_pow, aeval_rename, hG']
    simpa [Algebra.smul_def] using hq
  have hx₀ := aeval_eq_zero_of_specialization2 hB H hH
  simp only [H, map_sum, map_mul, map_pow, aeval_rename, hg] at hx₀
  simp only [Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    mul_one] at hx₀
  have hG₀ : G (q.coeff 0) = 0 := (algebraicIndependent_iff.1 hx) _ hx₀
  apply hqPos2
  have := hG (q.coeff 0)
  rw [hG₀, map_zero] at this
  exact Subtype.ext this.symm

theorem _root_.ArithmeticCore.SearchHeights2.generic_specialization_locus_spec : FiniteSpecialisationClassesStep := by
  intro hC N T Q hTAux
  classical
  refine ⟨?_, fun η x hx hR hB => ?_⟩
  · by_cases hex : ∃ baseMap, SelectedAlgebraicIndependent T baseMap ∧ HasCoordinateRelations N T Q baseMap
    swap
    · exact ⟨∅, fun η hη hr => (hex ⟨η, hη, hr⟩).elim⟩
    obtain ⟨baseMap, hEtaNonneg, -⟩ := hex
    let t₀ : Fin T.length → ℂ := fun l => baseMap (T.get l)
    let u₀ : ℕ → ℂ := fun l => if h : l < T.length then t₀ ⟨l, h⟩ else 0
    let S : Fin N → Set ℂ := fun i => Set.range t₀ ∪ {a | IsSimpleRootRelation (Q.getD i []) a u₀}
    have hS : ∀ i, (S i).Finite := fun i => (Set.finite_range t₀).union (finite_roots_of_poly_relation hC _ _)
    let e : (Fin N → ℂ) → ℕ → ℂ := fun v i => if h : i < N then v ⟨i, h⟩ else 0
    have hDataZ := (Set.Finite.pi (t := S) hS).image e
    refine ⟨hDataZ.toFinset, fun η hη hr => ?_⟩
    have := countable_mvPolynomial (ι := Fin T.length)
    obtain ⟨σ, hσ⟩ := exists_complex_end_of_ker_eq
      (aeval fun l : Fin T.length => η (T.get l) : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom
      (aeval t₀ : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom (by
        ext g
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor <;> intro h
        · rw [(injective_iff_map_eq_zero _).1 hη g h, map_zero]
        · rw [(injective_iff_map_eq_zero _).1 hEtaNonneg g h, map_zero])
    have hCardSigma2 : ∀ l, σ (η (T.get l)) = t₀ l := fun l => by simpa using hσ (X l)
    have hPick : ⇑σ ∘ selectCoordinates T η = u₀ := by
      rw [comp_select_coords _ (map_zero σ)]
      funext l
      by_cases h : l < T.length
      · simp [selectCoordinates, u₀, h, ← hCardSigma2 ⟨l, h⟩]
      · simp [selectCoordinates, u₀, h]
    have he : ∀ i : Fin N, e (fun i => σ (η i)) i = σ (η i) := fun i => by simp [e]
    have hrel : ∀ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => e (fun i => σ (η i)) i) f = σ (aeval (fun i : Fin N => η i) f) := by
      intro f
      have hFun : (fun i : Fin N => e (fun i => σ (η i)) i) = ⇑σ ∘ fun i : Fin N => η i := funext he
      rw [hFun, ringHom_comp_aeval]
    refine ⟨e fun i => σ (η i), hDataZ.mem_toFinset.2 ⟨fun i => σ (η i), fun i _ => ?_, rfl⟩,
      fun f hf => ?_, fun f hf => ?_⟩
    · by_cases hiAux2 : (i : ℕ) ∈ T
      · refine Or.inl ⟨⟨T.idxOf (i : ℕ), List.idxOf_lt_length_iff.2 hiAux2⟩, ?_⟩
        rw [← hCardSigma2, List.idxOf_get]
      · refine Or.inr ?_
        obtain ⟨h₁, h₂⟩ := (hr i i.2).resolve_left hiAux2
        have key : ∀ p : SearchProcedure2, p.val (prepend (σ (η i)) u₀) = σ (p.val (prepend (η i) (selectCoordinates T η))) := by
          intro p
          rw [val_eq_aeval_val_x hC (prepend (σ (η i)) u₀), val_eq_aeval_val_x hC (prepend (η i) (selectCoordinates T η)),
            ringHom_comp_aeval, comp_prepend, hPick]
        exact ⟨by rw [key, h₁, map_zero], by rw [key]; exact (map_ne_zero σ).2 h₂⟩
    · rw [hrel, hf, map_zero]
    · rw [hrel] at hf
      exact (map_eq_zero_iff σ σ.injective).1 hf
  · have hKer : RingHom.ker (aeval (fun i : Fin N => η i) : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom =
        RingHom.ker (aeval fun i : Fin N => x i : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom := by
      ext g
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ⟨aeval_eq_zero_of_specialization2 hB g, aeval_eq_zero_of_generic_spec hC hTAux hx hR hB g⟩
    have := countable_mvPolynomial (ι := Fin N)
    obtain ⟨σ, hσ⟩ := exists_complex_end_of_ker_eq _ _ hKer
    exact ⟨σ, fun i hi => by simpa using hσ (X ⟨i, hi⟩)⟩

end ArithmeticCore.SearchHeights2.FiniteSpecialisationClassesStep
