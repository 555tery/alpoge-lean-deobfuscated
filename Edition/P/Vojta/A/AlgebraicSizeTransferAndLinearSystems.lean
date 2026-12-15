/- Reading edition
Transfers algebraic size bounds across embeddings and changes of independent generators,
and obtains bounded solutions of consistent linear systems.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.F.FieldTowerDerivationCoordinates
public import P.Vojta.S.SpecialisedTangentFramesPart2
public import P.Vojta.A.AlgebraicSizeUnderBasisChange
public import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility.TowerPlaceSumComparison
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta
open Fintype (card)

theorem aeval_comp_ring_hom5 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem alg_of_size_map2 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : AlgOfSize2 g y x) : AlgOfSize2 g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_comp_ring_hom5, he, map_zero]

theorem alg_of_size_of_injective_map2 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize2 g (fun i => f (y i)) (f x)) : AlgOfSize2 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_comp_ring_hom5] at he
  rw [he, map_zero]

theorem alg_of_size_of_injective_reindex {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : AlgOfSize2 g y' x) :
    AlgOfSize2 g y x := by
  obtain ⟨H, hH, hb, hRealization⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.bounded_rename25 (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact hRealization

theorem alg_of_size_parameter {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize2 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _)
    (PolynomialBoundProperties.bounded_neg2 (PolynomialBoundProperties.bounded_X _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _)
    (PolynomialBoundProperties.bounded_c_of_nat_abs_le (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem coord_ne_zero_of_log_jacobian_det_ne_zero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : logJacobianDet d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold logJacobianDet
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem exists_bounded_linear_solution {G : ℕ → ℕ} (hG : Good G) (hMAux8 : Size2.ArithmeticSizeBounds G) (hR : Size2.QuotientClosure G) (E : IndependentParameterField)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, AlgOfSize2 g E.y (A m j)) (hb : ∀ m, AlgOfSize2 g E.y (b m))
    (hSolution : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, AlgOfSize2 (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := hSolution
  obtain ⟨r, f, e, hDetAux4, hSpan⟩ := Size2.BoundedLinearSystemSolution.exists_nonsingular_minor_spanning_rows2 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hIndexRelation
    by_contra hNonzero
    exact hDetAux4 (Matrix.det_zero_of_column_eq hNonzero fun i => by simp [M, hIndexRelation])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have hRowEq : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hDetAux4]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have hMatrixAlgSize : ∀ k₁ k₂, AlgOfSize2 g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, AlgOfSize2 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact hMatrixAlgSize k₁ k₂
      have hCramer : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hCramer]
      have hd := (hR E g (Fin r)).2 M hcard hMatrixAlgSize
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (hMAux8 E (G g) _ _ hd hd).2.2.2.1
      have hn' := Size2.BoundedLinearSystemSolution.alg_of_size_mono2 (Size2.BoundedLinearSystemSolution.le_growth20 hG (G g)) hn
      exact (hMAux8 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by have := hG.add_two_le_growth (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hSpan m)
    have hRowComb : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hRowComb, ← hc', hRowComb]
    simp only [hRowEq, hc']

theorem alg_of_size_trans_independent {G : ℕ → ℕ} (hG : Good G) (hD : Size2.HasTranscendenceBound G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, AlgOfSize2 g y (y' j)) {f : K} (hf : AlgOfSize2 (G g) y' f) : AlgOfSize2 (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have hSetAlgSize : ∀ v ∈ t, AlgOfSize2 g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (alg_of_size_parameter y i)
  obtain ⟨u, hsu, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v hWitness
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have hInsert : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨hInsert, Set.insert_subset hWitness hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := Size2.ScalarExtensionEquiv.card_le_of_independent_algebraic hy hind fun v =>
    Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hy (hSetAlgSize v (hut v.2))
  let inverseExponentialWeight : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  let deriv_eq_mul_log_deriv : IndependentParameterField := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have hY2 : ∀ i, AlgOfSize2 (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD inverseExponentialWeight g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact hSetAlgSize _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact hSetAlgSize _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : AlgOfSize2 (G g) ((↑) : u → K) f :=
    alg_of_size_of_injective_reindex (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, hsu ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have hgLe : g ≤ G g := by have := hG.add_two_le_growth g; omega
  refine hD deriv_eq_mul_log_deriv (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact hY2 i
  · have hle := Size2.ScalarExtensionEquiv.card_le_of_independent_algebraic hind hi fun o => by
      cases o with
      | none => exact Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hind hfu
      | some i => exact Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hind (hY2 i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end ArithmeticCore.V.Main7.Compatibility.TowerPlaceSumComparison

namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria.Compatibility TowerPlaceSumComparison
open ArithmeticCore.V.AbcCriteria.Compatibility.TowerPlaceSumComparisonReduction (derivation_map_eq_dual_sum linear_independent_deriv_vectors2 nonempty_lift_int algebraic_independent_comp_of_maps_onto2
  restrictPoint restrict_point_val)
open Fintype (card)

theorem size_comparison_of_derivation_extension : TowerPlaceSumComparisonReduction := by
  intro dual ext compare G G' hL hGrowthAux3 hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n shiftDerivation B _ u hX hOver hgen hcard
    hxs hus hjs
  classical
  obtain ⟨hMAux8, hR, hSize5, -, hQuot, -, -, hDerivationAux, -, -, -, -⟩ := hGrowthAux3
  have hG : Good G := hL.1
  have hLeOne2 : ∀ b, b ≤ G b := fun b => by have := hG.add_two_le_growth b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hMain3 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i hWitness hi => hL.le hWitness hi
  have hXs : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  have hCardLe40 := hXs.card_le
  set approxPoint : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with hYNonneg
  have hMappedIndep2 : AlgebraicIndependent ℚ approxPoint :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let liftExists4 : IndependentParameterField := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := approxPoint, indep := hMappedIndep2 }
  have hcs : ∀ k, AlgOfSize2 g approxPoint (algebraMap X.K K₁ (X.c k)) := fun k =>
    alg_of_size_map2 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let hFixedCone : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let hYVal : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have hAdjoinSumTop : IntermediateField.adjoin ℚ (Set.range (Sum.elim hFixedCone hYVal)) = ⊤ := by
    have hMapEq12 : (IntermediateField.adjoin ℚ (Set.range (Sum.elim hFixedCone hYVal))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have hWitness : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim hFixedCone hYVal))).map M.val := by
      rw [hMapEq12]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp hWitness
    rwa [show w = v from Subtype.ext hwv] at hw
  let baseField6 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range hFixedCone)
  have hAdjoinOverBaseTop : IntermediateField.adjoin baseField6 (Set.range hYVal) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, hAdjoinSumTop]
  have : Algebra.IsAlgebraic (Algebra.adjoin baseField6 (Set.range hYVal)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hAdjoinOverBaseTop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨powActRingHom, htS, hUniform⟩ := exists_isTranscendenceBasis_subset (R := baseField6) (Set.range hYVal)
  have : Finite powActRingHom := ((Set.finite_range hYVal).subset htS).to_subtype
  let n' := Nat.card powActRingHom
  let hEqS : Fin n' ≃ powActRingHom := (Finite.equivFin powActRingHom).symm
  have hpre : ∀ k, ∃ l, hYVal l = (hEqS k : M) := fun k => htS (hEqS k).2
  choose t hStrictAtK using hpre
  let YT : Fin n' → M := fun k => hYVal (t k)
  have hTLeY : IsTranscendenceBasis baseField6 YT := by
    have h := hUniform.comp_equiv hEqS
    convert h using 1
    funext k
    exact hStrictAtK k
  have hLeCardMu : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => hTLeY.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim hFixedCone hYVal))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hAdjoinSumTop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨hTauInv, htY, hDiffAt5⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim hFixedCone hYVal))
  have hFinite27 : hTauInv.Finite := (Set.finite_range _).subset htY
  let _ : Fintype hTauInv := hFinite27.fintype
  have hCardBound8 : card hTauInv ≤ card X.γ + card μ := by
    have hPreimage6 : ∀ v : hTauInv, ∃ q, Sum.elim hFixedCone hYVal q = v := fun v => htY v.2
    choose σ hσ using hPreimage6
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have hSizeG2 : ∀ v ∈ Set.range (Sum.elim hFixedCone hYVal), AlgOfSize2 g approxPoint (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let liftedFamily2 : hTauInv → K₁ := fun v => ((v : M) : K₁)
  have hLiftedIndep : AlgebraicIndependent ℚ liftedFamily2 := hDiffAt5.1.map' (f := M.val) Subtype.val_injective
  have hA1 := hLeOne2 g
  have hA2 := hLeOne2 (G g)
  have hB1 := h4 g
  have hTwoLe := h4 (G g)
  have hAlgSizeTransfer : ∀ v : M, AlgOfSize2 (G g) approxPoint (v : K₁) → AlgOfSize2 (G (G g)) ((↑) : hTauInv → M) v := by
    intro v hWitness
    refine alg_of_size_of_injective_map2 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine hSize5 liftExists4 (G g) (Option hTauInv) (fun o => o.elim (v : K₁) liftedFamily2)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact hWitness
      · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hSizeG2 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option hTauInv => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := hDiffAt5.isAlgebraic
      exact (hDiffAt5.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨Bound2, hScaledEq, hYBound6⟩ := dual M baseField6 n' YT hTLeY
  let Y : DerivationFrame :=
    { K := M, κ := baseField6, finiteSet := IntermediateField.fg_adjoin_of_finite (Set.finite_range hFixedCone)
      fg := ⟨Finset.univ.image hYVal, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hAdjoinOverBaseTop⟩
      s := n', T := YT, basis := hTLeY, D := Bound2, vertical := hScaledEq, dual := hYBound6 }
  have hSized2 : Sized2 (G (G g)) Y ((↑) : hTauInv → M) hFixedCone hYVal :=
    { indep := hDiffAt5.1
      base := rfl
      top := hAdjoinSumTop
      card_le := by show card hTauInv + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hcs k)),
        fun l => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs l)),
        fun k => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs (t k)))⟩ }
  have hCardLt : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := nonempty_lift_int (algebraMap M K₁) ι fun p => ⟨⟨ι p, hCardLt p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have hImageBound4 : ∀ a i, AlgOfSize2 (G (G g)) ((↑) : hTauInv → M) (ι' (u a i)) := fun a i =>
    hAlgSizeTransfer _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                           exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hus a i))
  have hJScaled : ∀ a, logJacobianDet shiftDerivation (u a) ≠ 0 ∧ AlgOfSize2 (G (G g)) ((↑) : hTauInv → M) (ι' (logJacobianDet shiftDerivation (u a))) := fun a =>
    ⟨(hjs a).1, hAlgSizeTransfer _ (by rw [show ((ι' (logJacobianDet shiftDerivation (u a)) : M) : K₁) = ι (logJacobianDet shiftDerivation (u a)) from hι' _]
                                       exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, hSSub2, hContract, hC⟩ := hcon (G (G g)) Y hTauInv X.γ μ ((↑) : hTauInv → M) hFixedCone hYVal hSized2 K₀ hfg ι' n shiftDerivation
    (x ∘ t) hT B u (by omega) hImageBound4 hJScaled
  have hAuxBound3 := hLeOne2 (G (G g))
  have hAFour := hLeOne2 (G (G (G g)))
  have hProductBound5 := hLeOne2 (G (G (G (G g))))
  have hFamilyAlgSize : ∀ f ∈ 𝒢, AlgOfSize2 (G (G (G (G g)))) approxPoint (f : K₁) := by
    intro f hf
    have h1 : AlgOfSize2 (G (G (G g))) liftedFamily2 (f : K₁) := alg_of_size_map2 (algebraMap M K₁) (h𝒢.2 f hf)
    exact alg_of_size_trans_independent hG hSize5 hMappedIndep2 hLiftedIndep (g := G (G g)) (by omega)
      (fun v => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hSizeG2 _ (htY v.2))) h1
  have hBaseMapEq : baseField6.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [hOver.1, hXs.base]
    simp only [baseField6, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hBasePreimage : ∀ c ∈ baseField6, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ baseField6.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [hBaseMapEq] at h
    exact (IntermediateField.mem_map _).mp h
  have hDBaseZero : ∀ a, ∀ c ∈ baseField6, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := hBasePreimage c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (Bound2 l v) :=
    fun a v => derivation_map_eq_dual_sum ext (algebraMap M K₁) baseField6 YT hTLeY Bound2 hScaledEq hYBound6 (𝒯.D a) (hDBaseZero a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := algebraic_independent_comp_of_maps_onto2 (algebraMap M K₁) baseField6 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := hBasePreimage c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← hBaseMapEq] at hc
        exact (IntermediateField.mem_map _).mp hc) hTLeY.1
    have hFun : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [hFun] at hind
    exact linear_independent_deriv_vectors2 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // logJacobianDet Bound2 (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let matchesActivity : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (Bound2 l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have hDetAux4 : ∀ p : B', (matchesActivity p).det = algebraMap M K₁ (logJacobianDet Bound2 (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [logJacobianDet, RingHom.map_det]
    rfl
  have hLogDerivSum : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * matchesActivity p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [matchesActivity, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have hD2 : ∀ a, liftExists4.StructuralData (G g) (fun i => 𝒯.D a (liftExists4.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [hOver.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (liftExists4.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by omega)
    · have h1 : 𝒯.D a (liftExists4.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [hOver.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (alg_of_size_one _)
      · exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by omega)
  have hderiv : ∀ a v, AlgOfSize2 (G g) approxPoint v → AlgOfSize2 (G (G g)) approxPoint (𝒯.D a v) := fun a v hWitness =>
    hDerivationAux liftExists4 (G g) (𝒯.D a) v (hD2 a) hWitness
  have hSizeAux4 : ∀ (p : B') k l, AlgOfSize2 (G (G (G (G (G (G g)))))) approxPoint (matchesActivity p l k) := by
    intro p k
    have hu0 : AlgOfSize2 g approxPoint (u'' p k) := hus _ _
    have hb : ∀ a, AlgOfSize2 (G (G (G g))) approxPoint (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 hu0)
      have h2 := (hMAux8 liftExists4 g _ _ hu0 hu0).2.2.2.1
      exact (hMAux8 liftExists4 (G (G g)) _ _ h1 (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA2 h2)).2.1
    have hN : ∀ a l, AlgOfSize2 (G (G (G g))) approxPoint (𝒯.D a (ι (x (t l)))) := fun a l =>
      Size2.ScalarExtensionEquiv.alg_of_size_mono2 hAuxBound3 (hderiv a _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs _)))
    obtain ⟨c, hCoeffMem28, hCoeffSpec8⟩ := exists_bounded_linear_solution hG hMAux8 hR liftExists4 (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => matchesActivity p l k, fun a => (hLogDerivSum p k a).symm⟩
    have heq : ∀ l, matchesActivity p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => matchesActivity p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, matchesActivity p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * matchesActivity p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (hLogDerivSum p k a).symm.trans (hCoeffSpec8 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact hCoeffMem28 l
  refine ⟨n', B', inferInstance, t, u'', matchesActivity, hLeCardMu, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => hLogDerivSum p k a⟩⟩, ?_⟩
  · rw [hDetAux4]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (coord_ne_zero_of_log_jacobian_det_ne_zero (hjs p.1.1).1 _)
  · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hMain3 6 le_rfl (by norm_num)) (hSizeAux4 p k l)
  intro F _ _ z hz a b
  have hAnalyticAux : ∀ v, AlgOfSize2 (G' g) approxPoint v → v ∈ z.A := fun v hWitness => hz v hWitness
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → AlgOfSize2 k approxPoint v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v hNz2 hWitness hk
    have hinv := (hMAux8 liftExists4 k v v hWitness hWitness).2.2.2.1
    have hmem := hAnalyticAux v (Size2.ScalarExtensionEquiv.alg_of_size_mono2 ((hLeOne2 k).trans hk) hWitness)
    exact ⟨hmem, (ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.val_inv_properties z hmem (hAnalyticAux _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hk hinv)) hNz2).1⟩
  have hGPrimeLeAux : G g ≤ G' g := hMain3 1 le_rfl (by norm_num)
  let extendedRep := restrictPoint (algebraMap M K₁) z
  have hValCompat2 : ∀ v, extendedRep.val v = z.val (algebraMap M K₁ v) := restrict_point_val _ z
  have hFamilyMem4 : ∀ f ∈ 𝒢, f ∈ extendedRep.A := fun f hf =>
    hAnalyticAux _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hMain3 4 le_rfl (by norm_num)) (hFamilyAlgSize f hf))
  obtain ⟨hψ, hMainBound⟩ := hC F extendedRep hFamilyMem4
  have hj : ∀ β, z.val (ι (logJacobianDet shiftDerivation (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 hGPrimeLeAux).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (coord_ne_zero_of_log_jacobian_det_ne_zero (hjs β).1 i)) (hus β i) hGPrimeLeAux).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (logJacobianDet shiftDerivation (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (matchesActivity β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (extendedRep.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (extendedRep.val c) ≤ m := fun c hc => by
        rw [hValCompat2]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, hESq⟩ := hMainBound w m hm hS β
      have hNonzero : logJacobianDet Bound2 (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact TowerPlaceSumComparisonReduction.val_zero2 extendedRep)
      have hJac : extendedRep.val (ι' (logJacobianDet shiftDerivation (u β))) = z.val (ι (logJacobianDet shiftDerivation (u β))) := by rw [hValCompat2, hι']
      have hdet' : extendedRep.val (logJacobianDet Bound2 (ι' ∘ u β ∘ e)) = z.val (matchesActivity ⟨(β, e), hNonzero⟩).det := by
        rw [hValCompat2, hDetAux4]
      refine ⟨⟨(β, e), hNonzero⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [hJac, hdet'] at he1
        exact he1
      · have h2 := hESq hw
        rw [hJac, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with hScaled8
  have hDegScaleNe : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hMem37 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    hAnalyticAux _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hA1.trans hGPrimeLeAux) (hcs k))
  have hHeight : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have hSizeBound39 := hFamilyAlgSize c (hContract hc)
    have hcMemGen : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ baseField6.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hSSub2 c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, hqPos2, hpq⟩ := hQuot liftExists4 (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hcs k)⟩ hSizeBound39 hcMemGen
    have hEvalAlgSize : AlgOfSize2 (G (G (G (G (G (G g)))))) approxPoint (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR liftExists4 (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hcs k))
        ⟨q, 1, hq, ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.bounded_one _, by simp, by simp⟩
    obtain ⟨hProduct, hqv⟩ := hnz _ _ hqPos2 hEvalAlgSize (hMain3 7 le_rfl (by norm_num))
    have hMemA : (c : K₁) ∈ z.A := hAnalyticAux _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hMain3 4 le_rfl (by norm_num)) hSizeBound39)
    obtain ⟨-, hValDiv3⟩ := ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.aeval_mem_and_val_aeval26 z _ hMem37 q
    obtain ⟨-, hEvalProducts⟩ := ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.aeval_mem_and_val_aeval26 z _ hMem37 p
    have hQuotBound : QuotOfSize2 (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← hValDiv3]; exact hqv, ?_⟩
      rw [← hValDiv3, ← hEvalProducts, ← ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.mem_and_val_mul z hProduct hMemA, hpq]
    exact hquot _ F X.γ _ _ hQuotBound
  have hCardEq : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card hContract).trans h𝒢.1
  have hHNonneg : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ hHeight
  have hEstimate20 : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have h6 : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.val_prod_le_add h3 h6
    exact hMain3 8 (hG.val_add_le (hG.up h3 (by norm_num)) hm) (by norm_num)
  have hAux : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right hCardEq hHNonneg))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast hEstimate20) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hAux (Nat.cast_nonneg _))

end ArithmeticCore.V.Main7.Compatibility
