/- Reading edition
Combines a transcendence degree inequality under specialisation with simultaneous
extension of derivations to establish a compatibility criterion for steps between group
points.
-/

module
public import P.Consequences.S.SpecialisationDifferencesInStabilizer
public import P.Consequences.S.StabilizerClosureSpecialization
public import P.Consequences.L.LinearDisjointnessIndependence

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace UsesStepsOfStabilizerClosure

theorem trdeg_le_of_vanishing_imp {E K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L]
    [Finite n] (ξ : n → K) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range ξ)) := by
  classical
  set PreservesUpper := IntermediateField.adjoin E (Set.range x)
  let x' : n → PreservesUpper := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : PreservesUpper, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have hMapEq12 : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val PreservesUpper) = PreservesUpper := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L) ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val PreservesUpper) := by
      rw [hMapEq12]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) PreservesUpper := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, htSpec, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  choose g hg using fun a : t => htSpec a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val PreservesUpper) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set adjoinXi := IntermediateField.adjoin E (Set.range ξ)
  let combined : n → adjoinXi := fun i => ⟨ξ i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hgAux10 : AlgebraicIndependent E (combined ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval ξ (rename g p) = 0 := by
      have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 adjoinXi.val (combined ∘ g) p
      rw [hp, map_zero] at this
      rw [aeval_rename]
      exact this
    have := h _ h1
    rwa [aeval_rename] at this
  rw [← hB.cardinalMk_eq_trdeg]
  exact hgAux10.cardinalMk_le_trdeg

theorem exists_common_derivation_extension {E K L M : Type} [Field E] [CharZero E] [Field K] [Field L] [Field M] [Algebra E K]
    [Algebra E L] [Algebra E M] (i : K →ₐ[E] M) (j : L →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i j)) (subgroupXPolynomial : Derivation E K K)
    (coordinateChart : Derivation E L L) : ∃ D : Derivation E M M, (∀ a, D (i a) = i (subgroupXPolynomial a)) ∧
        ∀ c, D (j c) = j (coordinateChart c) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨s', hs'⟩ := exists_isTranscendenceBasis E L
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_of_independent (C := M) (K := M)
    (algIndep_sum_of_productMap_inj i j hi hs.1 hs'.1) (Sum.elim (fun t => i (subgroupXPolynomial t)) fun t => j (coordinateChart t))
  refine ⟨D, fun a => ?_, fun c => ?_⟩
  · let _ : Algebra K M := i.toRingHom.toAlgebra
    have : IsScalarTower E K M := .of_algebraMap_eq fun c => (i.commutes c).symm
    have hZeroTerm : D.compAlgebraMap K - (Algebra.linearMap K M).compDer subgroupXPolynomial = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin _ ?_ (hs.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (i t) = i (subgroupXPolynomial t) := by simpa using hD (Sum.inl t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E K M => d a) hZeroTerm
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this
  · let _ : Algebra L M := j.toRingHom.toAlgebra
    have : IsScalarTower E L M := .of_algebraMap_eq fun c => (j.commutes c).symm
    have hZeroTerm : D.compAlgebraMap L - (Algebra.linearMap L M).compDer coordinateChart = 0 := by
      ext f
      rw [Derivation.zero_apply]
      refine FieldDerivations.derivation_zero_of_algebraic_adjoin _ ?_ (hs'.isAlgebraic_field.isAlgebraic f)
      rintro _ ⟨t, rfl⟩
      have h1 : D (j t) = j (coordinateChart t) := by simpa using hD (Sum.inr t)
      rw [Derivation.sub_apply]
      exact sub_eq_zero.2 h1
    have := congrArg (fun d : Derivation E L M => d c) hZeroTerm
    rw [Derivation.sub_apply, Derivation.zero_apply, sub_eq_zero] at this
    exact this

variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem log_derivative_zero_derivation (δ : S.G.RationalPoint2 L) : S.logDerivative 0 δ = 0 := by
  obtain ⟨o, ζ, hPowP, hζ⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous δ
  funext a
  rw [ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous a _ hζ hPowP]
  simp [importedLogForms.value2]

end UsesStepsOfStabilizerClosure

theorem uses_steps_of_subgroup_condition : UsesStepsOfStabilizerClosure := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen hClosed4 alpha2 hLamEq D'
  classical
  obtain ⟨o, ξ, hξ, hP, hGenAux2⟩ := id hgen
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E K L
  let WP := SpecialisationsClosedUnderSubAdd.logFormValueMap (E := S.E) S.ω o ξ
  have hLogDerivEq2 : ∀ D, S.logDerivative D P = WP D := fun D => funext fun a =>
    S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hP hξ
  have hWP : Function.Injective WP := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro D hD
    rw [LinearMap.mem_ker] at hD
    have hl := S.spanning K o ξ hξ (D.restrictScalars S.k) fun a => congrFun hD a
    rw [Submodule.mem_bot]
    refine Derivation.ext fun f => ?_
    rw [Derivation.zero_apply]
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hl l)
      (isAlgebraic_algebraMap (⟨f, hGenAux2 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  obtain ⟨m, e, σ, he, hKronecker, homogeneous_eq_span_variable_pow⟩ := FieldDerivations.exists_coordinate_basis (LinearMap.range WP)
  choose ThetaConjugation hDs using fun s => LinearMap.mem_range.1 (he s)
  obtain ⟨n, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := K) hGenAux2
  obtain ⟨bas, -⟩ := FieldDerivations.exists_dual_derivation_basis2 (C := K) (K := K) hy
  have hnm : n ≤ m := by
    refine DifferencesInStabilizerOfSteps.card_le_of_span
      (bas.linearIndependent.map' WP (LinearMap.ker_eq_bot.mpr hWP)) e fun t => ?_
    show WP (bas t) ∈ _
    rw [homogeneous_eq_span_variable_pow _ (LinearMap.mem_range_self WP (bas t))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨Q, hQ⟩ : ∃ Q, S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ = Q := ⟨_, rfl⟩
  have hPQ := UsesStepsOfStabilizerClosure.specialises_add_of_stabilizer_closure S P δ hClosed4 i j
  rw [hQ] at hPQ
  obtain ⟨b, ξ₁, x, hbSpec6, hQx, hxSpec7, hxc, hspec⟩ := hPQ.local_model_log_estimate S.homogeneous
  have hFBound2 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) ≤ n := by
    have := UsesStepsOfStabilizerClosure.trdeg_le_of_vanishing_imp ξ₁ x hspec
    rwa [ProductCompatibility.Generates2.adjoin_eq_top2 S hgen hbSpec6 hxSpec7.2.1, IntermediateField.topEquiv.trdeg_eq,
      ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin] at this
  let F := IntermediateField.adjoin S.E (Set.range x)
  let jInvariantFormula : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
  have hxF : IntermediateField.adjoin S.E (Set.range jInvariantFormula) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  obtain ⟨hSplit, shearedFiltration, point_count_hypotheses_is_formula⟩ := FieldDerivations.exists_finite_transcendence_basis (C := F) hxF
  obtain ⟨exists_basis2, hDualBasis5⟩ := FieldDerivations.exists_dual_derivation_basis2 (C := F) (K :=
      F) point_count_hypotheses_is_formula
  have hNormBound2 : hSplit ≤ n := by
    have h1 := point_count_hypotheses_is_formula.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at h1
    exact_mod_cast h1.trans_le hFBound2
  obtain ⟨w, hw⟩ : ∃ w : Fin hSplit → Fin S.ω.g → M, w = fun u a => F.val (S.ω.value2 a b jInvariantFormula (exists_basis2 u)) := ⟨_, rfl⟩
  have hV : ∀ D : Derivation S.E M M, S.logDerivative D Q ∈ Submodule.span M (Set.range w) := by
    intro D
    have h2 : S.logDerivative D Q = fun a => S.ω.value2 a b (fun l => F.val (jInvariantFormula l)) D :=
      funext fun a => S.G.sum_term_eq_triple_form S.homogeneous a _ hQx hxc
    rw [h2, hw]
    exact DifferencesInStabilizerOfSteps.logForm_mem_span_basis S.ω b jInvariantFormula point_count_hypotheses_is_formula
        (fun u => exists_basis2 u) hDualBasis5 F.val D
  have hDerivCompat2 : ∀ (subgroupXPolynomial : Derivation S.E K K) (coordinateChart : Derivation S.E L L) (D : Derivation S.E M M),
      (∀ a, D (i a) = i (subgroupXPolynomial a)) → (∀ c, D (j c) = j (coordinateChart c)) →
      S.logDerivative D Q = fun a => i (S.logDerivative subgroupXPolynomial P a) + j (S.logDerivative coordinateChart δ a) := by
    intro subgroupXPolynomial coordinateChart D hNondeg4 hDiffAux2
    rw [← hQ]
    funext a
    simp only [ProductCompatibility.logDerivative, map_add]
    rw [S.G.invariant_form_map S.homogeneous (i.restrictScalars S.k) a (subgroupXPolynomial.restrictScalars S.k) (D.restrictScalars S.k)
      (fun t => hNondeg4 t) P, S.G.invariant_form_map S.homogeneous (j.restrictScalars S.k) a (coordinateChart.restrictScalars S.k)
      (D.restrictScalars S.k) (fun t => hDiffAux2 t) δ]
    rfl
  have hu : ∀ s, (fun a => i (e s a)) ∈ Submodule.span M (Set.range w) := by
    intro s
    obtain ⟨D, hNondeg4, hDiffAux2⟩ := UsesStepsOfStabilizerClosure.exists_common_derivation_extension i j hi (ThetaConjugation s) 0
    have h1 := hDerivCompat2 (ThetaConjugation s) 0 D hNondeg4 hDiffAux2
    rw [UsesStepsOfStabilizerClosure.log_derivative_zero_derivation S, hLogDerivEq2, hDs] at h1
    have h3 : (fun a => i (e s a)) = S.logDerivative D Q := by
      rw [h1]
      funext a
      simp
    rw [h3]
    exact hV D
  have hind : LinearIndependent M (fun s a => i (e s a)) :=
    DifferencesInStabilizerOfSteps.linearIndependent_of_delta (σ := σ) fun s s' => by
      show i (e s (σ s')) = _
      rw [hKronecker]
      split_ifs <;> simp
  obtain ⟨D, hNondeg4, hDiffAux2⟩ := UsesStepsOfStabilizerClosure.exists_common_derivation_extension i j hi 0 D'
  have hxV := hV D
  rw [hDerivCompat2 0 D' D hNondeg4 hDiffAux2, UsesStepsOfStabilizerClosure.log_derivative_zero_derivation S] at hxV
  generalize hWitness : S.logDerivative D' δ = v at hxV ⊢
  have hxV2 : (fun a => j (v a)) ∈ Submodule.span M (Set.range w) := by simpa using hxV
  have hxu : (fun a => j (v a)) ∈ Submodule.span M (Set.range fun s a => i (e s a)) := by
    by_contra hx
    have hcons := linearIndependent_fin_cons.2 ⟨hind, hx⟩
    have hle := DifferencesInStabilizerOfSteps.card_le_of_span hcons w fun s => by
      refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hxV2
      · simpa using hu s
    omega
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hxu
  have hμs : ∀ s, μ s = j (v (σ s)) := by
    intro s
    have := congrFun hμ (σ s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finset.sum_eq_single s]
    · rw [hKronecker, if_pos rfl, map_one, mul_one]
    · intro s' _ hs'
      rw [hKronecker, if_neg hs', map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ s) h
  have hCoordExpansion : ∀ a, j (v a) = ∑ s, j (v (σ s)) * i (e s a) := by
    intro a
    have := congrFun hμ a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hμs] at this
    exact this.symm
  let B := Submodule.span S.E (Set.range v)
  haveI : Module.Finite S.E B := FiniteDimensional.span_of_finite S.E (Set.finite_range v)
  let hBoundA := Module.finBasis S.E B
  let l : Fin (Module.finrank S.E B) → L := fun u => (hBoundA u : L)
  have hl : LinearIndependent S.E l := hBoundA.linearIndependent.map' B.subtype (Submodule.ker_subtype B)
  let d : Fin S.ω.g → Fin (Module.finrank S.E B) → S.E := fun a => hBoundA.repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩
  have hMulAux : ∀ a, v a = ∑ u, d a u • l u := fun a => by
    have := congrArg Subtype.val (hBoundA.sum_repr ⟨v a, Submodule.subset_span ⟨a, rfl⟩⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this.symm
  have hCoeffBound : ∀ a u, algebraMap S.E K (d a u) = ∑ s, d (σ s) u • e s a := by
    intro a
    have e1 : j (v a) = ∑ u, algebraMap S.E M (d a u) * j (l u) := by
      rw [hMulAux a, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Algebra.smul_def]
    have e2 : ∀ s, j (v (σ s)) * i (e s a) = ∑ u, (d (σ s) u • i (e s a)) * j (l u) := by
      intro s
      rw [hMulAux (σ s), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, smul_mul_assoc, smul_mul_assoc, mul_comm]
    have e3 := hCoordExpansion a
    rw [e1] at e3
    simp only [e2] at e3
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e3
    have hs : ∑ u, i (algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) * j (l u) = 0 := by
      rw [← e3]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, i.commutes]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
    have h0 := UsesStepsOfStabilizerClosure.coeff_eq_zero_of_productMap_inj i j hi hl
      (κ := fun u => algebraMap S.E K (d a u) - ∑ s, d (σ s) u • e s a) hs
    intro u
    exact sub_eq_zero.1 (congrFun h0 u)
  have hN : ∀ u, ∃ D : Derivation S.E K K, S.logDerivative D P = fun a => algebraMap S.E K (d a u) := by
    intro u
    refine ⟨∑ s, algebraMap S.E K (d (σ s) u) • ThetaConjugation s, ?_⟩
    rw [hLogDerivEq2, map_sum]
    funext a
    simp only [map_smul, hDs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hCoeffBound a u]
    simp [Algebra.smul_def]
  have hLamNonneg : ∀ u, ∑ a, alpha2 a * d a u = 0 := fun u => hLamEq (fun a => d a u) (hN u)
  calc ∑ a, alpha2 a • v a = ∑ a, alpha2 a • ∑ u, d a u • l u := by simp only [← hMulAux]
    _ = ∑ u, (∑ a, alpha2 a * d a u) • l u := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hLamNonneg]

end ArithmeticResults.LogCotangent2
