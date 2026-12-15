/- Reading edition
Bounds iterates of growth functions and combines point and specialization hypotheses to
transfer integrality from arithmetic translates to coordinates over a subfield.
-/

module
public import P.Consequences.I.IntegralityFromArithmeticTranslates
public import P.Consequences.G.GeneratedFieldMembershipByAutomorphisms
public import P.Consequences.L.LogFormConjugationDescent

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

namespace IntegralApproximationReduction

theorem le_growth_function2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (n := b + 2) (by omega) (b + 2)).trans (hG.2 b))

theorem iterate_le_lift_of_le_iterate {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {i b : ℕ} (hi : i ≤ G^[99] b) : G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => le_growth_function2 hIndexJ.1 x) hi b).trans (hIndexJ.2 b)

theorem three_mul_iterate_twenty_add_le {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * G^[20] b + 20 ≤ G^[99] b := by
  have auxiliaryBlockCompatibility : id ≤ G := fun x => le_growth_function2 hG x
  have h4 : 4 ≤ G^[20] b := by
    have h1 : G^[1] b ≤ G^[20] b := Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num) b
    have h2 : 4 ≤ G b := by
      refine le_trans ?_ (hG.2 b)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have h21 : G (G^[20] b) ≤ G^[99] b := by
    rw [← Function.iterate_succ_apply' G 20 b]
    exact Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num) b
  have hp : 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := by
    calc 3 * G^[20] b + 20 ≤ (G^[20] b + 2) ^ 2 := by nlinarith
      _ ≤ (G^[20] b + 2) ^ (G^[20] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact hp.trans ((hG.2 _).trans h21)

theorem dataAndLawsOfSize_mono3 {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) :
    S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hSpan5.mono h, hRelBound4⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

theorem bounded_point_mono {S : ProductCompatibility} {g g' : ℕ} (h : g ≤ g') {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] {δ : S.G.RationalPoint2 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (hδ : S.PointOfSize g δ o b T) : S.PointOfSize g' δ o b T :=
  ⟨hδ.1, hδ.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono h⟩


theorem integral_transfer_of_arithmetic_shifts {G G' : ℕ → ℕ} (hAC : UsesStepsOfStabilizerClosure) (hIS : IntegralDifferenceTransfer) (hIndexJ : IteratedLift 1 G G')
    (hT : QuantitativeInputs G) (hRS : AlgebraicRootSizeBound G) (hFP : BoundedSubgroupDecomposition G) (hSLe7 : BoundedDifferenceEquations G)
    (S : ProductCompatibility) (g : ℕ) (θ : S.k) (hS : S.DataAndLawsOfSize g θ) (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (hZNondeg : S.specialisations Z = Set.univ)
    (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.RationalPoint2 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.DifferentialBasisData g θ P o ξ C) :
    ∃ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 (G^[3] g) q ∧ aeval ζ q ≠ 0 ∧
      ∀ (s : S.G.RationalPoint2 S.E) (gens8 : Fin (S.r + 1) → S.E), s.Has2 gens8 →
        (∀ l, Exceptional2 (G^[4] g) fun _ : Unit => gens8 l) →
        (∀ τ, ∃ x, (P - S.const Ω (S.act2 τ s)).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0) →
        ∃ (n : ℕ) (o' : Fin (S.r + 1)) (y : Fin (S.r + 1) → C), 0 < n ∧ n ≤ G' g ∧ S.ω.InChart2 o' y ∧
          (∀ l, AlgOfSize2 (G' g) Γ.u (y l) ∧
            algebraMap C Ω (y l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
          (∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
            (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
            ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value2 b o' y D') =
              n • ∑ b, Γ.lam i b • S.logDerivative D P b) ∧
          ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) →
            (∀ τ, ∃ x, (P - S.const Ω (S.act2 τ s)).Has2 x ∧ x chartIndex4 = 1 ∧ aeval x q ≠ 0 ∧ (∀ l, x l ∈ O) ∧
              (aeval x q)⁻¹ ∈ O) →
            HasIntegralChartWithEmptyBoundary S.ω.Λ O fun l => algebraMap C Ω (y l) := by
  classical
  have hG := hIndexJ.1
  have hResult2 : Size2.QuotientClosure G := hT.1.2.1
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap S.k C).injective
  obtain ⟨q, hqb, hSupport25, hA⟩ :=
    integral_of_arithmetic_translates hAC hG hT hRS hFP hSLe7 S g θ hS K₀ Z chartIndex4 ζ T₀ hDataZ hZNondeg Ω C P o ξ Γ
  refine ⟨q, hqb, hSupport25, fun s gens8 hs hBoundE2 hGood => ?_⟩
  obtain ⟨A, hNeBot, hCardA2, hAEval, hATC, hAProperty, hInO⟩ := hA s gens8 hs hBoundE2 hGood
  choose! a' optionExtend orderedDeltaFourthPowerValue hMapEq12 hya hHLocal hsa using hATC
  have hu : AlgebraicIndependent ℚ Γ.u := by
    have h1 : AlgebraicIndependent ℚ (fun i => algebraMap C Ω (Γ.u i)) := by
      simpa using Γ.basis.1.comp Sum.inl Sum.inl_injective
    exact AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom h1
  have hn : 0 < A.card := Finset.card_pos.2 hNeBot
  let e := A.equivFin
  have hgLe4 : g ≤ G^[20] g :=
    Function.monotone_iterate_of_id_le (fun x => le_growth_function2 hG x) (Nat.zero_le 20) g
  obtain ⟨o', z, hz, hPsiZeroAux, hzs⟩ := ProductCompatibility.exists_chart_sum_bounded S hResult2 hG (dataAndLawsOfSize_mono3 hgLe4 hS) hu hn
    (fun i => a' (e.symm i).1) (fun i => orderedDeltaFourthPowerValue (e.symm i).1) (fun i => hHLocal _ (e.symm i).2)
    (fun i l => hsa _ (e.symm i).2 l)
  have hMapSum3 : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) (∑ i, a' (e.symm i).1) = ∑ a ∈ A, a := by
    rw [map_sum, ← Finset.sum_coe_sort A (fun a => a), ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ => (hMapEq12 _ (e.symm i).2).symm
  have hDomain9 : (∑ a ∈ A, a).Has2 fun l => algebraMap C Ω (z l) := by
    rw [← hMapSum3]
    exact S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hPsiZeroAux
  have hInDomain : S.ω.InChart2 o' fun l => algebraMap C Ω (z l) :=
    FormCombinationDescent.inChart_map (IsScalarTower.toAlgHom S.k C Ω) hz
  have hIterate2 := three_mul_iterate_twenty_add_le hG g
  refine ⟨A.card, o', z, hn, hCardA2.trans (iterate_le_lift_of_le_iterate hIndexJ (by omega)), hz, fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (hzs l).mono ?_
    rw [← Function.iterate_add_apply]
    exact iterate_le_lift_of_le_iterate hIndexJ (by omega)
  · set w : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
    have hgen : gen w = IntermediateField.adjoin ℚ (Set.range w) := rfl
    have hw : ∀ i, w i ∈ gen w := fun i => by rw [hgen]; exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    have hPolyBound4 : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval w p ∈ gen w := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simpa using intCast_mem (gen w) c
      | add p p' hp hp' => simpa using add_mem hp hp'
      | mul_X p i hp => simpa using mul_mem hp (hw i)
    have hk : ∀ c : S.k, algebraMap S.k Ω c ∈ gen w := fun c => by
      obtain ⟨_, hD, -⟩ := hS
      let φ : S.k →ₐ[ℚ] Ω := (algebraMap S.k Ω).toRatAlgHom
      have hc : φ c ∈ (IntermediateField.adjoin ℚ {θ}).map φ :=
        (IntermediateField.mem_map _).2 ⟨c, by rw [hD.1]; trivial, rfl⟩
      rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
      exact (IntermediateField.adjoin_simple_le_iff.2 (hw none)) hc
    have hle : gen (fun i => algebraMap C Ω (Γ.u i)) ≤ gen w := by
      show IntermediateField.adjoin ℚ _ ≤ _
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, p', -, -, hp', hpp⟩ := Γ.quot i
      have hx : algebraMap C Ω (Γ.u i) = aeval w p / aeval w p' := by
        rw [eq_div_iff hp', mul_comm]; exact hpp
      show algebraMap C Ω (Γ.u i) ∈ (gen w : Set Ω)
      rw [SetLike.mem_coe, hx]; exact div_mem (hPolyBound4 p) (hPolyBound4 p')
    apply mem_gen_of_algebraic_of_fixed (k := S.k) w hk
    · obtain ⟨pp, hp0, hpx⟩ := (Γ.closure (algebraMap C Ω (z l))).1 ⟨z l, rfl⟩
      refine ⟨pp.map (IntermediateField.inclusion hle).toRingHom,
        (Polynomial.map_ne_zero_iff (IntermediateField.inclusion hle).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpx
    · intro σ hσ
      have hFixXi : ∀ l, σ (ξ l) = ξ l := fun l => hσ (some l)
      have hRewrite2 : A.image (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) = A :=
        Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun a ha => hAEval σ hFixXi a ha)
          (by rw [Finset.card_image_of_injective _ (S.G.map_injective3 S.homogeneous _)])
      have hs := Finset.sum_image (f := fun x : S.G.RationalPoint2 Ω => x) (s := A)
        (g := S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω)) fun x _ y _ h => S.G.map_injective3 S.homogeneous _ h
      rw [hRewrite2] at hs
      have hFixSum2 : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) (∑ a ∈ A, a) = ∑ a ∈ A, a := by
        rw [map_sum]; exact hs.symm
      have hSigmaAux16 : (∑ a ∈ A, a).Has2 fun l => σ (algebraMap C Ω (z l)) := by
        rw [← hFixSum2]; exact S.G.map_has_coords S.homogeneous (σ : Ω →ₐ[S.k] Ω) hDomain9
      obtain ⟨c, -, hc⟩ := hDomain9.exists_finite_approx_smul hSigmaAux16
      have hc1 : c = 1 := by
        have := congrFun hc o'
        simp only [hz.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
        exact this.symm
      have := congrFun hc l
      rw [hc1, one_smul] at this
      exact this
  · intro D D' hDLeftInv i
    rw [DifferentialDescentStatement.algebraMap_sum_value S.ω Γ.lam o' z D' D hDLeftInv i]
    have hWitness : ∀ b, S.ω.value2 b o' (fun l => algebraMap C Ω (z l)) D = S.logDerivative D (∑ a ∈ A, a) b := fun b => by
      rw [ProductCompatibility.logDerivative, S.G.sum_term_eq_triple_form S.homogeneous b (D.restrictScalars S.k) hDomain9 hInDomain]
      rfl
    have hsum : ∀ b, S.logDerivative D (∑ a ∈ A, a) b = ∑ a ∈ A, S.logDerivative D a b := fun b => map_sum _ _ _
    simp only [hWitness, hsum, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.smul_sum, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => hAProperty a ha D i
  · intro O hE hStepError
    obtain ⟨T, hT'⟩ := hIS S.k S.r S.ι S.ρ S.homogeneous S.ω S.G
    obtain ⟨H, hH⟩ := hT' Ω O fun t _ => by rw [IsScalarTower.algebraMap_apply S.k S.E Ω]; exact hE _
    refine (hH _ _ hDomain9).1 (H.sum_mem fun a ha => ?_)
    obtain ⟨x, hx, hxI⟩ := hInO O hE hStepError a ha
    exact (hH a x hx).2 hxI

end IntegralApproximationReduction

end ArithmeticResults.LogCotangent2
