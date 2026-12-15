/- Reading edition
Constructs an absolute derivation frame from a size-bounded relative configuration by
establishing transcendence bases, finite generation, coordinate reindexing equivalences,
and doubling of the size bound.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Arithmetic.S.SpecializationBoundMonotonicity
import P.Arithmetic.A.AlgebraicBoundsForCombinedSystems

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.Main7
open Fintype (card)

namespace ExistsAbsoluteFrame

open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.DerivationFrame.CombinedSystemSize (bounded_rename26 algOfSize_reindex_equiv)

theorem exceptional_comp_equiv {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) :
    Exceptional2 e (t ∘ π) ↔ Exceptional2 e t := by
  constructor
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π H, fun h => hH (rename_injective _ π.injective (by rw [h, map_zero])),
      bounded_rename26 π.injective hb, ?_⟩
    rw [aeval_rename]
    exact hz
  · rintro ⟨H, hH, hb, hz⟩
    refine ⟨rename π.symm H, fun h => hH (rename_injective _ π.symm.injective (by rw [h, map_zero])),
      bounded_rename26 π.symm.injective hb, ?_⟩
    have hc : (t ∘ π) ∘ π.symm = t := by
      funext p
      simp
    rw [aeval_rename, hc]
    exact hz

theorem alg_of_size_comp_equiv_iff {σ σ' F : Type} [CommRing F] {e : ℕ} (t : σ → F) (π : σ' ≃ σ) (x : F) :
    AlgOfSize2 e (t ∘ π) x ↔ AlgOfSize2 e t x :=
  ⟨algOfSize_reindex_equiv π.symm (fun p => by simp), algOfSize_reindex_equiv π fun _ => rfl⟩

theorem is_algebraic_of_alg_of_size {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {g : ℕ} {x : K} (h : AlgOfSize2 g y x) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hz⟩ := h
  have hn : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro hi
    apply hH
    have h1 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply algebraicIndependent_iff.1 hi
      rw [MvPolynomial.aeval_map_algebraMap]
      exact hz
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h1.trans (map_zero _).symm)
  rw [AlgebraicIndependent.option_iff] at hn
  by_contra hx
  exact hn ⟨hy, hx⟩

theorem is_algebraic_of_mem_intermediate_adjoin {K : Type} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : a ∈ IntermediateField.adjoin ℚ S) : IsAlgebraic (Algebra.adjoin ℚ S) a := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine IsAlgebraic.of_mul (y := s) (mem_nonZeroDivisors_of_ne_zero h0)
      (isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin ℚ S)) ?_
    rw [show s * (r / s) = r by field_simp]
    exact isAlgebraic_algebraMap (⟨r, hr⟩ : Algebra.adjoin ℚ S)

variable (X : GaussianRayAgreement) {g : ℕ}

theorem is_transcendence_basis_y (hS : X.Size2 g) : IsTranscendenceBasis ℚ X.y := by
  refine hS.indep.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩
  have hgen : ∀ x ∈ Set.range (Sum.elim X.c X.w) \ Set.range X.y,
      IsAlgebraic (Algebra.adjoin ℚ (Set.range X.y)) x := by
    rintro _ ⟨⟨l, rfl⟩, -⟩
    cases l with
    | inl k => exact is_algebraic_of_alg_of_size hS.indep (hS.size.1 k)
    | inr l => exact is_algebraic_of_alg_of_size hS.indep (hS.size.2.1 l)
  have ha : a ∈ gen (Sum.elim X.c X.w) := by
    rw [hS.top]
    exact IntermediateField.mem_top
  exact IsAlgebraic.adjoin_of_forall_isAlgebraic hgen (is_algebraic_of_mem_intermediate_adjoin ha)

theorem transcendence_basis_over_bot2 (hT : IsTranscendenceBasis ℚ X.y) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (coord2 X) := by
  have h2 : IsTranscendenceBasis ℚ (coord2 X) := by
    show IsTranscendenceBasis ℚ (X.y ∘ finSumFinEquiv.symm)
    exact (isTranscendenceBasis_equiv _).2 hT
  haveI : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ X.K) := Algebra.IsIntegral.of_finite ℚ _
  exact (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ X.K)).1 h2

theorem top_fg_over_bot (hS : X.Size2 g) : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
  rw [IntermediateField.fg_def]
  refine ⟨Set.range (Sum.elim X.c X.w), Set.finite_range _, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff, ← hS.top]
  exact IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ hx)

theorem top_fg_of_size (hS : X.Size2 g) : (⊤ : IntermediateField ℚ X.K).FG := by
  rw [IntermediateField.fg_def]
  exact ⟨_, Set.finite_range (Sum.elim X.c X.w), hS.top⟩

theorem derivation_eq_zero_of_mem_bot3 (E : Derivation ℚ X.K X.K) {x : X.K} (hx : x ∈ (⊥ : IntermediateField ℚ X.K)) : E x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact E.map_algebraMap q

theorem sum_apply' {ι : Type} (t : Finset ι) (f : ι → Derivation ℚ X.K X.K) (x : X.K) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem linear_independent_derivations_of_dual {n : ℕ} {T : Fin n → X.K} {D : Fin n → Derivation ℚ X.K X.K}
    (hDual : ∀ i j, D i (T j) = if i = j then 1 else 0) : LinearIndependent X.K D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrArg (fun d : Derivation ℚ X.K X.K => d (T i)) hc
  simpa [sum_apply', hDual] using this

theorem base_coord_mem_kappa (hS : X.Size2 g) (k : Fin X.m) : X.c (X.j k) ∈ X.κ := by
  rw [hS.base]
  exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩

theorem vertical_deriv_coord (hS : X.Size2 g) (a : Fin X.s) (j : Fin (X.m + X.s)) :
    X.D a (coord2 X j) = if Fin.natAdd X.m a = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective j
  rcases p with k | b
  · have hc : coord2 X (finSumFinEquiv (Sum.inl k)) = X.c (X.j k) := by simp [coord2, GaussianRayAgreement.y]
    rw [hc, X.vertical a _ (base_coord_mem_kappa X hS k), if_neg]
    intro h
    have h1 := congrArg Fin.val h
    have h2 := k.isLt
    simp at h1
    omega
  · have hc : coord2 X (finSumFinEquiv (Sum.inr b)) = X.T b := by simp [coord2, GaussianRayAgreement.y]
    rw [hc, X.dual]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have h1 := congrArg Fin.val h
      simp at h1
      exact Fin.ext (by simpa using h1)

def absCoordEquiv : Fin 0 ⊕ Fin (X.m + X.s) ≃ Fin X.m ⊕ Fin X.s :=
  (Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm

theorem chart_y_eq_comp_equiv (A : AbsoluteFrame X) : A.chart2.y = X.y ∘ absCoordEquiv X := by
  funext p
  rcases p with i | i
  · exact i.elim0
  · first | rfl | simp [absCoordEquiv, coord, GaussianRayAgreement.y]

theorem y_alg_of_size (hS : X.Size2 g) (p : Fin X.m ⊕ Fin X.s) : AlgOfSize2 g X.y (X.y p) := by
  rcases p with k | a
  · exact hS.size.1 (X.j k)
  · exact hS.size.2.2 a

theorem chart_size_two_mul (A : AbsoluteFrame X) (hS : X.Size2 g) : A.chart2.Size2 (2 * g) := by
  have hy : ∀ p, A.chart2.y p = X.y (absCoordEquiv X p) := fun p => congrFun (chart_y_eq_comp_equiv X A) p
  have hle : g ≤ 2 * g := by omega
  refine ⟨?_, ?_, ?_, ?_, ⟨fun j => j.elim, fun l => ?_, fun i => ?_⟩⟩
  · rw [chart_y_eq_comp_equiv X A]
    exact (algebraicIndependent_equiv _).2 hS.indep
  · show (⊥ : IntermediateField ℚ X.K) = IntermediateField.adjoin ℚ (Set.range (Empty.elim : Empty → X.K))
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  · show IntermediateField.adjoin ℚ (Set.range (Sum.elim (Empty.elim : Empty → X.K) (Sum.elim X.c X.w))) = ⊤
    rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
    exact hS.top
  · have := hS.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    show Fintype.card (Fin 0 ⊕ Fin (X.m + X.s)) + Fintype.card Empty + Fintype.card (X.γ ⊕ X.ι) + (X.m + X.s) ≤ 2 * g
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
    omega
  · rcases l with k | l
    · exact algOfSize_reindex_equiv _ hy (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.alg_of_size_mono2 (hS.size.1 k) hle)
    · exact algOfSize_reindex_equiv _ hy (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.alg_of_size_mono2 (hS.size.2.1 l) hle)
  · exact algOfSize_reindex_equiv _ hy
      (ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.alg_of_size_mono2 (y_alg_of_size X hS (finSumFinEquiv.symm i)) hle)

end ExistsAbsoluteFrame

open ExistsAbsoluteFrame in
theorem absolute_frame_reduction : AbsoluteFrameReduction := by
  intro exists_vanishing_dual _ vert X g hS
  have hT := is_transcendence_basis_y X hS
  have hB := transcendence_basis_over_bot2 X hT
  obtain ⟨D, hVanish2, hDual⟩ := exists_vanishing_dual X.K ⊥ (X.m + X.s) (coord2 X) hB
  have hDualPair : LogJacobianBounds.IsDualDerivationFamily ⊥ D (coord2 X) := ⟨fun i => hVanish2 i, hDual⟩
  have hExp : ∀ E : Derivation ℚ X.K X.K, E = ∑ j, E (coord2 X j) • D j :=
    fun E => vert X.K ⊥ _ (coord2 X) D hB hDualPair E fun x hx => derivation_eq_zero_of_mem_bot3 X E hx
  let shiftDerivation : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K) :=
    Basis.mk (linear_independent_derivations_of_dual X hDual) fun E _ => by
      rw [hExp E]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hDerivative : ∀ i, shiftDerivation i = D i := fun i => Basis.mk_apply _ _ _
  have hRestrict2 : ∀ a, D (Fin.natAdd X.m a) = X.D a := by
    intro a
    rw [hExp (X.D a)]
    simp only [vertical_deriv_coord X hS, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : AbsoluteFrame X := ⟨shiftDerivation, hB, top_fg_over_bot X hS, top_fg_of_size X hS, fun i j => by rw [hDerivative]; exact hDual i j,
    fun a => by rw [hDerivative]; exact hRestrict2 a⟩
  refine ⟨A, chart_size_two_mul X A hS, hT, fun R _ φ e => ?_⟩
  have hc : φ ∘ A.chart2.y = (φ ∘ X.y) ∘ absCoordEquiv X := by rw [chart_y_eq_comp_equiv X A]; rfl
  rw [hc]
  exact ⟨exceptional_comp_equiv _ _, alg_of_size_comp_equiv_iff _ _⟩

end ArithmeticCore.TangentBounds
