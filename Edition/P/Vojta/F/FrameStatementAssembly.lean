/- Reading edition
Assembles transcendence-basis extension facts, the maximizing tuple lemma and growth
bounds into a proof of the frame statement for bounded derivation families.
-/

module
public import P.Vojta.P.PlaceNormAndValuationBasics
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.L.LogJacobianTranscendenceCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open StatementData ArithmeticCore.V.Vojta ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.TensorValuationExtension.isNormalizedIntegral ArithmeticCore.V.AbcCriteria LogJacobianBounds LocalLogJacobianLowerBound.Frames2
open ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.Local2 (placeAbsoluteValue place_absolute_value_apply place_norm_nonneg)
open ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.DerivationCriterion (sum_smul_derivations_apply algebraic_independent_of_log_dual)

theorem frame_statement_holds : LocalLogJacobianReduction := by
  intro dual ext lift hWeighted3 G G' hL hS hC hE hV X g b J ξ D t hR hXi8 hVanish hξ ht ht' w
  classical
  obtain ⟨hAdd, hResult2, -, -, -, -, -, hDerivationAux, -⟩ := hS
  have hG : Good G := hL.1
  obtain ⟨hAtomCount2, -, -, hgen⟩ := hR
  let E₀ : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hAtomCount2.indep }
  have hcard := hAtomCount2.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have hXiAux2 : IsTranscendenceBasis X.κ ξ :=
    (algebraic_independent_of_log_dual X.κ hXi8).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have CanMatch : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have hComp2 : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.iterate_growth_le_tower h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize2 (G^[k] g) X.y x → AlgOfSize2 (G^[k'] g) X.y x :=
    fun h hx => algOfSize_mono13 (hComp2 h) hx
  have hAProp : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → AlgOfSize2 (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (algOfSize_mono13 (hL.le le_rfl hk) hx)
  have hZeroTerm : ∀ {k : ℕ}, 1 ≤ k → AlgOfSize2 (G^[k] g) X.y 0 := fun hk =>
    algOfSize_zero9 ((show 1 ≤ G^[1] g from (hG.add_two_le_growth g).trans' (by omega)).trans (hComp2 hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, AlgOfSize2 (G^[k] g) X.y x → AlgOfSize2 (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [CanMatch] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize2 (G^[k] g) X.y x → AlgOfSize2 (G^[k] g) X.y x' →
      AlgOfSize2 (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [CanMatch] at h
  have hDivEq2 : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize2 (G^[k] g) X.y x → AlgOfSize2 (G^[k] g) X.y x' →
      AlgOfSize2 (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have hD2 : ∀ j i, AlgOfSize2 (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [hAtomCount2.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change AlgOfSize2 _ _ (D j (X.c (X.j k)))
      rw [hXi8.1 j _ hc]
      exact hZeroTerm le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (hVanish.2.2 j i)
  have hCoeff2 : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → AlgOfSize2 (G^[k] g) X.y x →
      AlgOfSize2 (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := hDerivationAux E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.le_growth_iterate k g), hyg.trans (hG.le_growth_iterate k g),
      fun i => hmono hk (hD2 j i)⟩ hx
    rwa [CanMatch] at h
  have hJac : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, AlgOfSize2 (G^[1] g) X.y (u k)) →
      AlgOfSize2 (G^[5] g) X.y (logJacobianDet (D ∘ B) u) := by
    intro u B hu
    have hEntryBound : ∀ a i, AlgOfSize2 (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      hDivEq2 (hCoeff2 (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (hResult2 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.le_growth_iterate 4 g))) fun a i => hEntryBound a i
    rwa [CanMatch] at h
  obtain ⟨hFin4, hNcard2⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.le_growth_iterate 1 g))
  have hSFinite : {f : X.K | f ∈ adjoinParameters X.κ t ∧ f ≠ 0 ∧ AlgOfSize2 (G^[1] g) X.y f}.Finite :=
    hFin4.subset fun f hf => hf.2.2
  let values5 : Finset X.K := hSFinite.toFinset
  have hMemIff9 : ∀ f, f ∈ values5 ↔ f ∈ adjoinParameters X.κ t ∧ f ≠ 0 ∧ AlgOfSize2 (G^[1] g) X.y f := fun f =>
    hSFinite.mem_toFinset
  have hCardBound13 : Fintype.card values5 ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hSFinite, ← CanMatch]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) hFin4).trans hNcard2
  have hPos12 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, logJacobianDet (D ∘ B₀) t ≠ 0 := by
    obtain ⟨ExpansionTermIndex, hIncl2, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨coordDeriv3, hDerivNe⟩ := dual X.K X.κ ExpansionTermIndex Subtype.val hBs
    have hDNe : ∀ k l, coordDeriv3 ⟨t k, hIncl2 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := hDerivNe.2 ⟨t k, hIncl2 ⟨k, rfl⟩⟩ ⟨t l, hIncl2 ⟨l, rfl⟩⟩
      by_cases hkLeLam : k = l
      · subst hkLeLam
        simpa using h
      · have hNonzero : (⟨t k, hIncl2 ⟨k, rfl⟩⟩ : ExpansionTermIndex) ≠ ⟨t l, hIncl2 ⟨l, rfl⟩⟩ :=
          fun e => hkLeLam (ht.injective (congrArg Subtype.val e))
        simpa [hkLeLam, hNonzero] using h
    have h := det_logDerivative_eq_sum X.κ ext hXiAux2 hXi8 (L := X.K) (fun k => coordDeriv3 ⟨t k, hIncl2 ⟨k, rfl⟩⟩)
      (fun k => hDerivNe.1 _) t
    have hdiag : (Matrix.of fun a i => coordDeriv3 ⟨t a, hIncl2 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, hDNe, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hPos12 i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have htMem9 : ∀ k, t k ∈ values5 := fun k => (hMemIff9 _).2 ⟨(le_sup_right : _ ≤ adjoinParameters X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), hPos12 k, hmono (Nat.zero_le 1) (ht' k)⟩
  have hTupleMem : ∀ u : Fin b → X.K, (∀ k, u k ∈ values5) →
      logJacobianDet (D ∘ B₀) u ∈ X.z.A ∧ (logJacobianDet (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := hJac u B₀ fun k => ((hMemIff9 _).1 (hu k)).2.2
    ⟨hAProp (by norm_num) h, hAProp (by norm_num) (hinv h)⟩
  let coordLevel : (Fin b → values5) → ℚ := fun σ => X.z.val (logJacobianDet (D ∘ B₀) fun k => (σ k : X.K))
  have hj : coordLevel ≠ 0 := by
    intro h
    exact val_ne_zero2 X.z (hTupleMem t htMem9).1 (hTupleMem t htMem9).2 hB₀ (congrFun h fun k => ⟨t k, htMem9 k⟩)
  obtain ⟨σ, hSigma, hσ⟩ := hWeighted3 ℚ values5 (placeAbsoluteValue w) b (fun f => X.z.val (f : X.K)) coordLevel hj
  let embedVals : Fin b → X.K := fun k => (σ k : X.K)
  have hValuesMem3 : ∀ k, embedVals k ∈ values5 := fun k => (σ k).2
  have hTauNonneg : ∀ k, embedVals k ≠ 0 := fun k => ((hMemIff9 _).1 (hValuesMem3 k)).2.1
  have hUpdate : ∀ a (f : values5), (fun k => (Function.update σ a f k : X.K)) = Function.update embedVals a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [embedVals]
    · simp [embedVals, Function.update_of_ne hk]
  have hUpdateMem2 : ∀ a (f : values5) k, Function.update embedVals a (f : X.K) k ∈ values5 := by
    intro a f k
    rw [← hUpdate]
    exact (Function.update σ a f k).2
  have hDetNeZero10 : logJacobianDet (D ∘ B₀) embedVals ≠ 0 := fun h => hSigma (by
    change X.z.val (logJacobianDet (D ∘ B₀) embedVals) = 0
    rw [h, val_zero2])
  let r : Fin b → values5 → X.K := fun a f => logJacobianDet (D ∘ B₀) (Function.update embedVals a (f : X.K)) / logJacobianDet (D ∘ B₀) embedVals
  have hrBound5 : ∀ a f, AlgOfSize2 (G^[7] g) X.y (r a f) := fun a f =>
    hDivEq2 (hJac _ B₀ fun k => ((hMemIff9 _).1 (hUpdateMem2 a f k)).2.2) (hJac embedVals B₀ fun k => ((hMemIff9 _).1 (hValuesMem3 k)).2.2)
  have hValR : ∀ a f, placeAbsoluteValue w (X.z.val (r a f)) =
      placeAbsoluteValue w (coordLevel (Function.update σ a f)) / placeAbsoluteValue w (coordLevel σ) := by
    intro a f
    rw [val_div3 X.z (hTupleMem _ (hUpdateMem2 a f)).1 (hTupleMem embedVals hValuesMem3).1 (hTupleMem embedVals hValuesMem3).2, map_div₀]
    simp only [coordLevel, hUpdate]
    rfl
  have hAbsPos : 0 < placeAbsoluteValue w (coordLevel σ) := (placeAbsoluteValue w).pos hSigma
  have hRLe10 : ∀ a f, placeAbsoluteValue w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [hValR, div_le_one hAbsPos]
    exact (hσ a f).1
  have hStrictBound6 : ∀ a (f : values5), placeAbsoluteValue w (X.z.val (f : X.K)) = 1 → placeAbsoluteValue w (X.z.val (embedVals a)) ≠ 1 →
      placeAbsoluteValue w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [hValR, div_lt_one hAbsPos]
    exact (hσ a f).2 h1 h2
  let matchesActivity : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (embedVals i) / embedVals i
  let subgroupXPolynomial : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, matchesActivity⁻¹ a c • D (B₀ c)
  have hDAux4 : ∀ a y, subgroupXPolynomial a y / y = logJacobianDet (D ∘ B₀) (Function.update embedVals a y) / logJacobianDet (D ∘ B₀) embedVals := by
    intro a y
    have h1 : subgroupXPolynomial a y / y = Matrix.mulVec matchesActivity⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [subgroupXPolynomial, sum_smul_derivations_apply, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [logJacobianDet]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [matchesActivity]
    · simp [hi, matchesActivity]
  have hDerivConst2 : ∀ a, ∀ x ∈ X.κ, subgroupXPolynomial a x = 0 := by
    intro a x hx
    simp only [subgroupXPolynomial, sum_smul_derivations_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [hXi8.1 _ x hx, mul_zero]
  have hDerivEmbed : ∀ a i, subgroupXPolynomial a (embedVals i) = if a = i then embedVals i else 0 := by
    intro a i
    have h := hDAux4 a (embedVals i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self hDetNeZero10] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (hTauNonneg a)).1 h
    · have hz : logJacobianDet (D ∘ B₀) (Function.update embedVals a (embedVals i)) = 0 := by
        simp only [logJacobianDet]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (hTauNonneg i)
  choose variables2 hUpperBound2 using fun a => lift X.K (subgroupXPolynomial a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have hGenEq4 : gen c' = (adjoinParameters X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [adjoinParameters, hAtomCount2.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hGenIff : ∀ y ∈ adjoinParameters X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [hGenEq4]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have hGenLift : ∀ f ∈ gen c', ∃ f' ∈ adjoinParameters X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [hGenEq4] at hf
    exact (IntermediateField.mem_map _).1 hf
  let limitExtension : IndependentParameterField :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := hAtomCount2.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed limitExtension.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have hAlgSizeMapIff : ∀ {k : ℕ} {x : X.K}, AlgOfSize2 k limitExtension.y (algebraMap X.K M x) ↔ AlgOfSize2 k X.y x :=
    algOfSize_map_iff (algebraMap X.K M) (algebraMap X.K M).injective
  have product_le_saturatedFamily : limitExtension.StructuralData g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => hAlgSizeMapIff.2 (by
    cases o with
    | inl k => exact hAtomCount2.size.1 k
    | inr k => exact ht' k)⟩
  have hKey5 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : values5), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (logJacobianDet (D ∘ B) embedVals))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (logJacobianDet (D ∘ B) embedVals)) := by
    intro O hQ S hr
    have hbound : ∀ a, DerivativeGrowthOnSizedElements limitExtension O (S a) (variables2 a) (gen c') (G g) := by
      intro a f hf hFrameEstimate
      obtain ⟨f', hf', rfl⟩ := hGenLift f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have hfPrimeMem : f' ∈ values5 := (hMemIff9 f').2 ⟨hf', h0, hAlgSizeMapIff.1 hFrameEstimate⟩
        have heq : variables2 a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', hfPrimeMem⟩) := by
          rw [hUpperBound2, ← map_div₀, hDAux4]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', hfPrimeMem⟩).1
        · rw [heq]
          exact (hr a ⟨f', hfPrimeMem⟩).2 hs hu
    choose D'' hAgree hBounded3 using fun a => hE limitExtension O g (X.γ ⊕ Fin b) c' hQ product_le_saturatedFamily (S a) (variables2 a) (hbound a)
    refine exists_logJacobian_valuation_gt_one X.κ ext hXiAux2 hXi8 O embedVals hTauNonneg S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [hAgree a _ (hGenIff x ((le_sup_left : X.κ ≤ adjoinParameters X.κ t) hx)), hUpperBound2, hDerivConst2 a x hx, map_zero]
    · rw [hAgree a _ (hGenIff _ ((hMemIff9 _).1 (hValuesMem3 i)).1), hUpperBound2, hDerivEmbed]
      split_ifs <;> simp
    · exact hBounded3 a _ (Set.mem_univ _) (hAlgSizeMapIff.2 (hξ j))
  have hFamilyBound9 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, AlgOfSize2 (G^[7] g) X.y (a i)) → E₀.StructuralData (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.le_growth_iterate 7 g), hc, hs⟩
  have hOneLeCard2 : Fintype.card (Fin b × values5) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.val_prod_le_add (hbs.trans (hsg.trans (hG.le_growth_iterate 2 g))) hCardBound13
  have hCardSum2 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.twice_pow_le (i := 0) hsg (hbs.trans hsg)
  have hDetSize3 : ∀ B : Fin b → Fin X.s, AlgOfSize2 (G^[7] g) X.y (logJacobianDet (D ∘ B) embedVals) := fun B =>
    hmono (by norm_num) (hJac embedVals B fun k => ((hMemIff9 _).1 (hValuesMem3 k)).2.2)
  have hContainsGrowth : ContainsAlgebraicElementsOfSize (G (G^[7] g)) E₀.y X.z := fun f hf => hAProp (k := 8) (by norm_num) (by rwa [CanMatch] at hf)
  obtain ⟨N, hNLeMul, hNPos, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × values5) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => logJacobianDet (D ∘ B) embedVals) (hFamilyBound9 _ (hOneLeCard2.trans (hComp2 (by norm_num))) fun p => hrBound5 p.1 p.2)
    (hFamilyBound9 _ (hCardSum2.trans (hComp2 (by norm_num))) hDetSize3)
    (fun O hQ hO => (hKey5 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (placeAbsoluteValue w) hContainsGrowth fun p => hRLe10 p.1 p.2
  simp only [place_absolute_value_apply] at hB₁
  have hOneLe30 : (1 : ℝ) ≤ G' g := by
    have h := (hG.add_le_iterate 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have hScaledLower : 1 ≤ (G' g : ℝ) * placeNorm w (X.z.val (logJacobianDet (D ∘ B₁) embedVals)) := by
    have hsAux7 : archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.add_two_le_growth (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold archimedeanFactor2
      split_ifs <;> constructor <;> linarith
    have hProdBound : (N : ℝ) * archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.val_prod_le_add (i := 8) (CanMatch 7 ▸ hNLeMul) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have hAuxBound : (G (G^[7] g) : ℝ) = G^[8] g := by rw [CanMatch]
      calc (N : ℝ) * archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left hsAux7.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [hAuxBound]
        _ ≤ G' g := h'
    have h1 := one_le_nat_mul_placeNorm hNPos w
    have hj0 := place_norm_nonneg w (X.z.val (logJacobianDet (D ∘ B₁) embedVals))
    calc (1 : ℝ) ≤ N * placeNorm w N := h1
      _ ≤ N * (archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) * placeNorm w (X.z.val (logJacobianDet (D ∘ B₁) embedVals))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * archimedeanFactor2 (placeAbsoluteValue w) (G (G^[7] g) : ℝ) * placeNorm w (X.z.val (logJacobianDet (D ∘ B₁) embedVals)) := by ring
      _ ≤ G' g * placeNorm w (X.z.val (logJacobianDet (D ∘ B₁) embedVals)) := mul_le_mul_of_nonneg_right hProdBound hj0
  have hLargePrimeLower : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ placeNorm w (X.z.val (logJacobianDet (D ∘ B₁) embedVals)) := by
    intro q hw hq
    subst hw
    have hqBound3 : N < q := lt_of_le_of_lt (by rw [CanMatch] at hNLeMul; exact hL.le hNLeMul (by norm_num)) hq
    rw [show archimedeanFactor2 (placeAbsoluteValue (some q)) (G (G^[7] g) : ℝ) = 1 by simp [archimedeanFactor2, placeNorm_padic_nonarchimedean q], one_mul,
      placeNorm_nat_eq_one_of_lt hNPos hqBound3] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, placeNorm w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, placeNorm w (X.z.val (logJacobianDet (D ∘ B) embedVals)) ≤ 1) →
      ∀ a₀, placeNorm w (X.z.val (embedVals a₀)) ≠ 1 → False := by
    intro q hw hq hAdmissibleWidth hJacUnit a₀ ha₀
    have hXiMem : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨hAProp (k := 0) (by norm_num) (hξ j), hAProp (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have hMemAndInv : ∀ f : values5, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((hMemIff9 _).1 f.2).2.2
      ⟨hAProp (by norm_num) h, hAProp (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × values5) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => logJacobianDet (D ∘ B) embedVals)
    let b₂ : (Fin b × values5) ⊕ values5 → X.K :=
      Sum.elim (fun p => if placeNorm w (X.z.val (embedVals p.1)) ≠ 1 ∧ placeNorm w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if placeNorm w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < placeNorm w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have hMemA : Fintype.card ((Fin b × values5) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have hAuxBound2 : X.s ≤ G^[3] g := hsg.trans (hG.le_growth_iterate 3 g)
      exact (hG.val_add_le (hOneLeCard2.trans (hComp2 (by norm_num))) (hG.val_add_le (hG.val_add_le hAuxBound2 hAuxBound2)
        (hCardSum2.trans (hComp2 (by norm_num))))).trans (hComp2 (by norm_num))
    have hB3 : Fintype.card ((Fin b × values5) ⊕ values5) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.val_add_le hOneLeCard2 (hCardBound13.trans (hComp2 (by norm_num)))).trans (hComp2 (by norm_num))
    have hsA : ∀ i, AlgOfSize2 (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact hrBound5 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact hDetSize3 B
    have hsB : ∀ i, AlgOfSize2 (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change AlgOfSize2 _ _ (ite _ _ _)
        split_ifs
        · exact hrBound5 a f
        · exact hZeroTerm (by norm_num)
      · have h := ((hMemIff9 _).1 f.2).2.2
        change AlgOfSize2 _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact hZeroTerm (by norm_num)
    have hAbsLeOne2 : ∀ i, placeAbsoluteValue w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact hRLe10 a f
      · exact (hAdmissibleWidth j).le
      · change placeNorm w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [val_inv13 X.z (hXiMem j).1 (hXiMem j).2, ← place_absolute_value_apply, map_inv₀, place_absolute_value_apply, hAdmissibleWidth j, inv_one]
      · exact hJacUnit B
    have hVal2 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : values5, O.valuation (algebraMap X.K M f) = 1 → placeNorm w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra hNonzero
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne hNonzero with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have hXiBall : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (hXiAux2.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (hXiAux2.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (hKey5 O hQ (fun a => placeNorm w (X.z.val (embedVals a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ hXiBall
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, hNTwoBound, hN2Aux, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (hFamilyBound9 _ hMemA hsA) (hFamilyBound9 _ hB3 hsB) hVal2
      ℚ X.z (placeAbsoluteValue w) hContainsGrowth hAbsLeOne2
    subst hw
    have hqBound3 : N₂ < q := lt_of_le_of_lt (by rw [CanMatch] at hNTwoBound; exact hL.le hNTwoBound (by norm_num)) hq
    rw [show archimedeanFactor2 (placeAbsoluteValue (some q)) (G (G^[7] g) : ℝ) = 1 by simp [archimedeanFactor2, placeNorm_padic_nonarchimedean q], one_mul,
      place_absolute_value_apply, placeNorm_nat_eq_one_of_lt hN2Aux hqBound3, place_absolute_value_apply] at hk
    have hUpper : placeNorm (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change placeNorm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact hStrictBound6 a f hc.2 hc.1
        · rw [val_zero2]
          simp [placeNorm]
      · change placeNorm _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [val_inv13 X.z (hMemAndInv f).1 (hMemAndInv f).2, ← place_absolute_value_apply, map_inv₀, place_absolute_value_apply]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [val_zero2]
          simp [placeNorm]
    exact not_le.2 hUpper hk
  have hAlgIndep8 : ∀ k, embedVals k ∈ adjoinParameters X.κ t ∧ AlgOfSize2 (G' g) X.y (embedVals k) := fun k =>
    ⟨((hMemIff9 _).1 (hValuesMem3 k)).1, algOfSize_mono13 (hL.le le_rfl (by norm_num)) ((hMemIff9 _).1 (hValuesMem3 k)).2.2⟩
  by_cases hCases : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, placeNorm w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < placeNorm w (X.z.val (logJacobianDet (D ∘ B) embedVals))
  · obtain ⟨q, hw, hq, hAdmissibleWidth, B, hB⟩ := hCases
    exact ⟨embedVals, B, hAlgIndep8, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨embedVals, B₁, hAlgIndep8, hScaledLower, fun q hw hq => ⟨hLargePrimeLower q hw hq, fun hAdmissibleWidth => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq hAdmissibleWidth (fun B => not_lt.1 fun h => hCases ⟨q, hw, hq, hAdmissibleWidth, B, h⟩) a₀ ha₀

end ArithmeticCore.V.Main7.HeightTransfer2
