/- Reading edition
Combines polynomial substitution and specialisation estimates to bound the sum of
coordinate heights by exceptional prime norms and a field discriminant term.
-/

module
public import P.Consequences.C.CombinedParameterAndCoordinateTuple
public import P.Consequences.C.CoordinateBasisAndBoundedPairs
public import P.Consequences.I.IndependentDifferentialMinorRatios
public import P.Consequences.B.BoundedDifferentialMinorsAndRatios
public import P.Consequences.S.SpecialisationAndLogJacobianEstimate
public import P.Consequences.P.PolynomialDetectingExceptionalTuples
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.B.BoundedSolutionsOverGeneratedFields
public import P.Vojta.L.LocalToGlobalPolynomialHeightBounds
public import P.Consequences.L.LogJacobianTuplesAndHeightControl

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open NumberField Height Module MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem is_algebraic_of_alg_of_size2 {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : AlgOfSize2 e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨right_base_of_compatible_forms, hp0, hpx⟩ := Size2.SpanBounds.is_algebraic_adjoin_of_alg_of_size9 hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨right_base_of_compatible_forms.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem mem_and_val_aeval_int2 {K F σ : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.val_intCast2 a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.mem_and_val_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.mem_and_val_mul hp.1 (hx i), hp.2]⟩

private theorem pair_bounded_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : PairBounded2 g P T) : PairBounded2 g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (polynomial_bound_properties2 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, hPolyNeZero8, hPolyBound18, hHeightBound2⟩ := h3 b
  exact ⟨H, hPolyNeZero8, (polynomial_bound_properties2 _ ℤ _ _ H H).1 h hPolyBound18, hHeightBound2⟩

open Classical in
private def coordinateSubstitution {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def substitutedCoordinates {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem aeval_coordinate_substitution {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (coordinateSubstitution W b) = substitutedCoordinates W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [coordinateSubstitution, substitutedCoordinates]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [coordinateSubstitution, substitutedCoordinates, h]

private theorem substituted_coordinates_self {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    substitutedCoordinates W W = paddedCoordinates W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [substitutedCoordinates, paddedCoordinates]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [substitutedCoordinates, paddedCoordinates, nonzeroEntry, h]

private theorem coe_aeval_pair_coords {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (pairCoords W) Q : gen W) : C) = aeval (paddedCoordinates W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, pairCoords]

private theorem aeval_bind_coordinate_substitution {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (coordinateSubstitution W) Q) = aeval (substitutedCoordinates W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => aeval_coordinate_substitution W x b)

private theorem aeval_bind_eq_coe_restricted {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (coordinateSubstitution W) Q) = ((aeval (pairCoords W) Q : gen W) : C) := by
  rw [aeval_bind_coordinate_substitution, substituted_coordinates_self, coe_aeval_pair_coords]

private theorem point_val_zero {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [RationalPoint2.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  exact ⟨a, b, (polynomial_bound_properties2 _ ℤ _ _ a a).1 h ha, (polynomial_bound_properties2 _ ℤ _ _ b b).1 h hb, hNonneg6, hab⟩

private theorem alg_of_size_mono5 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g w x) : AlgOfSize2 g' w x := by
  obtain ⟨H, hPolyNeZero8, hPolyBound18, hHeightBound2⟩ := hx
  exact ⟨H, hPolyNeZero8, (polynomial_bound_properties2 _ ℤ _ _ H H).1 h hPolyBound18, hHeightBound2⟩

theorem specialised_coordinate_height_bound {G : ℕ → ℕ} (hGrowth9 : Good G) (hT : QuantitativeInputs G) (S : ProductCompatibility) (g : ℕ)
    (θ : S.k) (hS : S.DataAndLawsOfSize g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (hLamLowerBound : ∀ i, Exceptional2 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (hPreserves3 : ∀ D, PreservesFormImage w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, Bounded2 (G^[90] m) h ∧
      aeval (coordinateGenerators θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises2 (coordinateGenerators θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, hBounded2, -⟩ := growth_closure_properties_hold G hGrowth9
  obtain ⟨hL, -, hPBound2, -, -, -, -, hCompat3, hF3⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := coordinateGenerators θ lam y with hCast2
  have hHalfBound : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (hGrowth9.2 m)
  set m₁ := G m with hMOneDef
  have hCardBound6 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have hgLeMOne : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, AlgOfSize2 m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, hPolyNeZero8, hPolyBound18, hHeightBound2⟩ := hAtomCount2 i
    exact ⟨H, hPolyNeZero8, (polynomial_bound_properties2 _ ℤ _ _ H H).1 (by omega) hPolyBound18, hHeightBound2⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => is_algebraic_of_alg_of_size2 hind (hAtomCount2 i)
  obtain ⟨shiftDerivation, hDual⟩ := exists_dual_derivations W T₀ hind halg
  set P := pairOfGenerators W shiftDerivation with hPEq
  have hBControl : PairBounded2 (G m₁) P (pairCoordIndex T₀) := pair_bounded_of_coordinate_relations hL hGrowth9 W T₀ shiftDerivation m₁ hCardBound6 hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, hJNonneg, hIndep44⟩ := exists_independent_eval_det_ratios S g θ hθ C N p n o y lam w hy hPreserves3 T₀ hT₀ hind halg shiftDerivation j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => selectedRowDet S θ lam y hθ n o j₀ shiftDerivation (J s) with hF4
  obtain ⟨hQf, hAAux5⟩ := bounded_eval_dets_and_ratios hL hGrowth9 S g θ hS hθ C N p n o y lam hLamLowerBound
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ hgLeMOne hCardBound6 T₀ hind hsz₁ shiftDerivation hDual j₀ (J 0) hJNonneg
  obtain ⟨B, auxSetB, hBCard, hB, hBSpec10, hKey2⟩ := specialised_log_jacobian_estimate hL hGrowth9 S g θ hS hθ C N p n o y lam w hLamLowerBound hy m₁ hgLeMOne
    hCardBound6 T₀ hind hsz₁ shiftDerivation hDual j₀ J
  set g₂ := G^[20] m₁ with hgTwoDef
  set g' := 2 * G g₂ with hGPrimeDef
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have hGMOneLeGTwo : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have hMOne3 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have hGTwoLe2 : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have hGLe3 : G g₂ ≤ g' := by omega
  have hGPrimeLeGrowth : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have hGOne : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hGrowth9.2 b)
  have hPowTwoLe2 : 2 ≤ g' := by have := hGOne g₂; omega
  obtain ⟨pp, q, hpq, hHeightBound2⟩ := hCompat3 g₂ P (pairCoordIndex T₀) f (pair_bounded_mono hGMOneLeGTwo hBControl) hIndep44 fun i => hQf (J i)
  have hCardBLe : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact hBCard.trans (hGTwoLe2.trans hGLe3)
  obtain ⟨auxSetA, hASpec2, hFApplied⟩ := hF3 g' P (pairCoordIndex T₀) B (fun β => β.1)
    (pair_bounded_mono (hGMOneLeGTwo.trans (hGTwoLe2.trans hGLe3)) hBControl) hDual hCardBLe
    (fun β i => quot_of_size_mono (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : IndependentParameterField := { K := P.K, τ := Fin T₀.card, y := P.x ∘ pairCoordIndex T₀, indep := hBControl.2.1 }
  set g₃ := G^[4] g' with hgThreeDef
  set 𝒢 : Finset P.K := auxSetA ∪ auxSetB ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with hSetDef3
  have hfNeZero2 : f 0 ≠ 0 := hJNonneg
  have hFew : Field.IsAdmissible8 g₃ E.y 𝒢 := by
    have hGrowthBound5 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((auxSetA.card + auxSetB.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have hTCardLe : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : auxSetA.card ≤ G^[1] g' := hASpec2.1
      have hb : auxSetB.card ≤ G^[1] g' := hBSpec10.1.trans (hGTwoLe2.trans (hGLe3.trans hGPrimeLeGrowth))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (hGTwoLe2.trans (hGLe3.trans (hGPrimeLeGrowth.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (hBounded2 1 g' _ _ ha hb).1
      have s2 := (hBounded2 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := hGOne (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have hSumEstimate3 := (hBounded2 3 g' _ _ s2 h3).1
      exact hc1.trans hSumEstimate3
    · intro t ht
      rw [hSetDef3] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact alg_of_size_mono5 hGrowthBound5 (hASpec2.2 t ht)
          · exact alg_of_size_mono5 ((hGTwoLe2.trans (hGLe3.trans hGPrimeLeGrowth)).trans hGrowthBound5) (hBSpec10.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact alg_of_size_mono5 ((hGTwoLe2.trans (hGLe3.trans hGPrimeLeGrowth)).trans hGrowthBound5) (hAAux5 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (hAAux5 (J 0)) (hAAux5 (J 0))).2.2.2.1)
        exact alg_of_size_mono5 ((hGLe3.trans hGPrimeLeGrowth).trans hGrowthBound5) h
  have hFrameCond : E.StructuralData g₃ P.x := by
    have hMOneLeGThree : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (hGMOneLeGTwo.trans (hGTwoLe2.trans (hGLe3.trans
      (hle 0 4 g' (by norm_num)))))
    have hGCube : G m₁ ≤ g₃ := hGMOneLeGTwo.trans (hGTwoLe2.trans (hGLe3.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => alg_of_size_mono5 hGCube (hBControl.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans hMOneLeGThree)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans hMOneLeGThree
  obtain ⟨h₁, hb₁, hFamilyBound10, hPoint4⟩ := hPBound2 E g₃ (Fin (P.M + 1)) P.x 𝒢 hFrameCond P.auxProof hFew
  obtain ⟨evalQ, hQb, hQSpec23, hIndep17⟩ := exists_exceptional_test_polynomial hGrowth9 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (pairCoordIndex T₀) evalQ
    with hPrimeDef2
  refine ⟨bind₁ (coordinateSubstitution W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have hGTwoEq : g₂ = G^[21] m := it 20 1
    have hIterate22 : G g₂ = G^[22] m := by rw [hGTwoEq, ← Function.iterate_succ_apply' G]
    have hGPrimeIterateBound : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (hBounded2 22 m (G g₂) (G g₂) hIterate22.le hIterate22.le).1
      rw [hGPrimeDef]; omega
    have hGGPrimeBound : G g' ≤ G^[24] m := (hBounded2 23 m g' g' hGPrimeIterateBound hGPrimeIterateBound).2.2.2.2.2
    have hGThreeBound : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl hGPrimeIterateBound).trans (it 4 23).le
    have hGGThreeBound : G g₃ ≤ G^[28] m := (hBounded2 27 m g₃ g₃ hGThreeBound hGThreeBound).2.2.2.2.2
    have hExpFactor : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have hQBound3 : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans hExpFactor
      have := (hBounded2 24 m _ _ hGGPrimeBound hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := hIterate22.le.trans (hle 22 28 m (by norm_num))
    have hb1 : Bounded2 (G^[28] m) h₁ := (polynomial_bound_properties2 _ ℤ _ _ h₁ h₁).1 hGGThreeBound hb₁
    have hb2 : Bounded2 (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (polynomial_bound_properties2 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (polynomial_bound_properties2 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have hBBound : Bounded2 (G^[28] m) (rename (τ := Fin (P.M + 1)) (pairCoordIndex T₀) evalQ) :=
      (polynomial_bound_properties2 _ _ _ 0 evalQ evalQ).2.2.2.2.2.2.2.2.2.1 ((polynomial_bound_properties2 _ ℤ _ _ evalQ evalQ).1 hQBound3 hQb) _
    have hProdBound : Bounded2 (G^[28] m + G^[28] m + G^[28] m) h' :=
      (polynomial_bound_properties2 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((polynomial_bound_properties2 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) hBBound
    have hcp : ∀ b, Bounded2 1 (coordinateSubstitution W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (polynomial_bound_properties2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [coordinateSubstitution] using h1
      | succ b =>
        simp only [coordinateSubstitution, Fin.cons_succ]
        split_ifs
        · have h1 := (polynomial_bound_properties2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (polynomial_bound_properties2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have hIndep10 := (polynomial_bound_properties2 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 hProdBound (coordinateSubstitution W) hcp
    refine (polynomial_bound_properties2 _ ℤ _ _ (bind₁ (coordinateSubstitution W) h') (bind₁ (coordinateSubstitution W) h')).1 ?_ hIndep10
    have s1 := (hBounded2 28 m _ _ le_rfl le_rfl).1
    have s2 := (hBounded2 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have hSumEstimate3 := (hBounded2 30 m _ _ s2 s2).1
    rw [mul_one]
    exact hSumEstimate3.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [hPrimeDef2, map_mul]
      refine mul_ne_zero (mul_ne_zero hFamilyBound10 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq hfNeZero2
      · exact fun h0 => hIndep17 (P.x ∘ pairCoordIndex T₀) hBControl.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((aeval_bind_eq_coe_restricted W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := substitutedCoordinates W x with hXPrimeEq
    have hspec : Specialises2 P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (coordinateSubstitution W) Q) = 0 :=
        (aeval_bind_eq_coe_restricted W Q).trans (by rw [show (aeval (pairCoords W) Q : gen W) = 0 from hQ]; rfl)
      exact (aeval_bind_coordinate_substitution W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((aeval_bind_coordinate_substitution W x h').trans h0)
    simp only [hPrimeDef2, map_mul] at hxh
    have hLower : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have hhAux : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have hhAux2 : aeval x' (rename (τ := Fin (P.M + 1)) (pairCoordIndex T₀) evalQ) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, hGeneratorsMem2, hzx⟩ := hPoint4 F x' hspec hLower
    have hAnalyticAux : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have hzVal : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have hNotExceptional3 : ¬ Exceptional2 (G g') (x' ∘ pairCoordIndex T₀) :=
      hQSpec23 (x' ∘ pairCoordIndex T₀) fun h0 => hhAux2 ((aeval_rename _ _ _).trans h0)
    have hErrorBound3 : ∀ e ≤ G g', ¬ Exceptional2 e (x' ∘ pairCoordIndex T₀) := fun e he ⟨H, hPolyNeZero8, hPolyBound18, hHeightBound2⟩ =>
      hNotExceptional3 ⟨H, hPolyNeZero8, (polynomial_bound_properties2 _ ℤ _ _ H H).1 he hPolyBound18, hHeightBound2⟩
    have hzBound3 : (fun i => z.val (P.x (pairCoordIndex T₀ i))) = x' ∘ pairCoordIndex T₀ := funext fun i => (hzx _).2
    have hValNotExceptional : ¬ Exceptional2 (G g') (fun i => z.val (P.x (pairCoordIndex T₀ i))) := by
      have e : (fun i => z.val (P.x (pairCoordIndex T₀ i))) = x' ∘ pairCoordIndex T₀ := funext fun i => (hzx _).2
      rw [e]; exact hNotExceptional3
    have hApplied4 := (hFApplied F z fun t ht => hGeneratorsMem2 t (by
      rw [hSetDef3]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left hValNotExceptional
    have hHeightAux16 := (hHeightBound2 F x' hspec).resolve_left (hErrorBound3 _ (hmono 1 1 _ _ le_rfl (hGTwoLe2.trans hGLe3)))
    have hfA : ∀ s, f s ∈ z.A := fun s => hGeneratorsMem2 _ (by
      rw [hSetDef3]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have hf0VanishA : f 0 ∈ z.A := hfA 0
    have hInvMemA3 : (f 0)⁻¹ ∈ z.A := hGeneratorsMem2 _ (by rw [hSetDef3]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hValFZeroNe : z.val (f 0) ≠ 0 := (LogJacobianHeightBound2.val_ne_zero_and_val_inv z hf0VanishA hInvMemA3 hfNeZero2).1
    have hint : ∀ v ∉ T, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => z.val (trivialAbelianVariety S θ lam y j l) := by
      intro v hWitness
      obtain ⟨j, hj⟩ := hTi v hWitness
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases hWNeZero : W (some (.inr (j, l))) = 0
      · have hp0 : trivialAbelianVariety S θ lam y j l = 0 := Subtype.ext hWNeZero
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using hWNeZero)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact point_val_zero z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : trivialAbelianVariety S θ lam y j l = pairCoords W b := Subtype.ext (by simp [b, pairCoords, paddedCoordinates, nonzeroEntry, hWNeZero]; rfl)
        have hWitness : z.val (trivialAbelianVariety S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [hWitness]
        simp [hXPrimeEq, b, substitutedCoordinates, hWNeZero]
    obtain ⟨a, b, hHeightAux17⟩ := hKey2 F z (fun t ht => hGeneratorsMem2 t (by
      rw [hSetDef3]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) hAnalyticAux ⟨0, hValFZeroNe⟩ T hint
    have hLogHeightBound : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := hHeightAux16
    have hSection : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using hhAux
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := mem_and_val_aeval_int2 z P.x hAnalyticAux (pp s)
          have h2 := mem_and_val_aeval_int2 z P.x hAnalyticAux (pp 0)
          rw [hzVal] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.mem_and_val_mul h1.1 hf0VanishA, z.mem_and_val_mul h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have hOff2 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [hOff2, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 hValFZeroNe)]
    have hNormSqLog : placeLogSum (fun β : B => z.val ((pairOfGenerators W shiftDerivation).logJacobian2 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := hApplied4 a b
      rw [hzVal] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set jetNorm := logHeight fun s => z.val (f s)
    set Frame2 := placeLogSum (fun β : B => z.val ((pairOfGenerators W shiftDerivation).logJacobian2 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with hADef
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with hCoeffDef4
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with hConstDef4
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with hdDef2
    have hHxBound : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := hLogHeightBound
    have hEvalHeightBound : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ jetNorm := hSection
    have hHeightSumBound3 : jetNorm ≤ Frame2 + ST + c1 := hHeightAux17
    have hHeightLinearBound : Frame2 ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := hNormSqLog
    have hNonneg : 0 ≤ A := Nat.cast_nonneg _
    have hHxNonneg : 0 ≤ Hx := logHeight_nonneg _
    have hSTNonneg : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hdNonneg : 0 ≤ d := Nat.cast_nonneg _
    have hTen : 0 ≤ c1 := Nat.cast_nonneg _
    have hTwentyLeC : 0 ≤ c2 := Nat.cast_nonneg _
    have hgTwoA : (g' : ℝ) = 2 * A := by simp [hGPrimeDef, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [hgTwoA, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      hHxBound.trans (mul_le_mul_of_nonneg_left (by linarith [hEvalHeightBound, hHeightSumBound3, hHeightLinearBound]) hNonneg)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε hHxNonneg
    have hHx : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have hCoord : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases hWNeZero : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using hWNeZero)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact hHxNonneg
      · have h := Northcott3.logHeight_coord_le_cons_one (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, hWNeZero, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with hKEq
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => hCoord i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hIterate22 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have hDoubleLeIterate : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (hBounded2 22 m _ _ hIterate22.le hIterate22.le).1
      omega
    have hKRelation : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have hScaledKBound : K * (2 * G g₂) ≤ G^[24] m := (hBounded2 23 m _ _ hKRelation hDoubleLeIterate).2.1
    have valuation_nat_cast_eq_one : K * (2 * G g₂) ≤ G^[90] m := hScaledKBound.trans (hle 24 90 m (by norm_num))
    have hProductBound26 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set scaleK := m + finrank ℚ F with hbSq
      have hmb : m ≤ scaleK := by rw [hbSq]; exact Nat.le_add_right _ _
      have hDegreeBound16 : finrank ℚ F ≤ scaleK := by rw [hbSq]; exact Nat.le_add_left _ _
      have hMulBound6 : K * (2 * G g₂) ≤ G^[24] scaleK := hScaledKBound.trans (hmono 24 24 m scaleK le_rfl hmb)
      have hGPrimeLe3 : g' ≤ G^[23] scaleK := (by rw [hGPrimeDef]; exact hDoubleLeIterate : g' ≤ G^[23] m).trans (hmono 23 23 m scaleK le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] scaleK := fun i => hmono 0 i _ _ (Nat.zero_le _) hDegreeBound16
      have s := (hBounded2 23 scaleK _ _ hGPrimeLe3 (hdb 23)).1
      have hGPrimeDegreeBound : G (g' + finrank ℚ F) ≤ G^[25] scaleK := (hBounded2 24 scaleK _ _ s s).2.2.2.2.2
      have hMOneBound2 : m₁ ≤ G^[1] scaleK := hmono 1 1 m scaleK le_rfl hmb
      have s' := (hBounded2 1 scaleK _ _ hMOneBound2 (hdb 1)).1
      have hIterateDegreeBound : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] scaleK :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 scaleK).symm.le
      have t1 := (hBounded2 25 scaleK _ _ (hdb 25) hGPrimeDegreeBound).1
      have t2 := (hBounded2 26 scaleK _ _ t1 (hIterateDegreeBound.trans (hle 22 26 scaleK (by norm_num)))).1
      have hEstimate13 := (hBounded2 27 scaleK _ _ (hMulBound6.trans (hle 24 27 scaleK (by norm_num))) t2).2.1
      exact hEstimate13.trans (hle 28 90 scaleK (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [hADef]; exact_mod_cast valuation_nat_cast_eq_one
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [hADef, hCoeffDef4, hConstDef4, hdDef2]; exact_mod_cast hProductBound26
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left hHx (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 hSTNonneg
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg hdNonneg hTen) (sub_nonneg.2 hD1)
          have auxiliaryBlockCompatibility : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [auxiliaryBlockCompatibility]; linarith
        have e3 : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have hEstimate12 : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
