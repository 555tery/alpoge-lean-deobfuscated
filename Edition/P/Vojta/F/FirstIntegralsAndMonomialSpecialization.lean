/- Reading edition
Combines invariance of first integrals under equal derivation spans with nonvanishing of
specialized monomials and bounds on growth iterates.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2 IndependentOverConstants)
open Fintype (card)

private theorem bounded_mono57 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono57 hb hg, he⟩

private theorem size_mono21 {X : GaussianRayAgreement} {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono2 (h.size.1 j) hg,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hg, fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩

private theorem ht_rat_nonneg3 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem admissible_mono5 {X : GaussianRayAgreement} {g g' e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.Admissible4 g' e' J := by
  obtain ⟨hs, ht, hsAux7, hgen⟩ := h
  have hIndexJ : 0 ≤ J := (Nat.cast_nonneg e).trans hsAux7.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heBound2 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨size_mono21 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' hIndexJ),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' hIndexJ)⟩,
    ⟨heBound2.trans hsAux7.1, fun k => (mul_le_mul_of_nonneg_right heBound2 (ht_rat_nonneg3 _)).trans (hsAux7.2 k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 hf he)⟩

private theorem represents_with_opposite_mono2 {X : GaussianRayAgreement} {g g' : ℕ} {Φ : Finset X.K} (h : X.RepresentsWithOpposite g Φ) (hg : g ≤ g') :
    X.RepresentsWithOpposite g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => alg_of_size_mono2 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem bounded_independent_derivations_mono {X : GaussianRayAgreement} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.IndependentVerticalDerivations g v) (hg : g ≤ g') : X.IndependentVerticalDerivations g' v :=
  ⟨h.1, h.2.1, fun a i => alg_of_size_mono2 (h.2.2 a i) hg⟩

private theorem derivation_eq_zero_of_mem_span {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem first_integrals_of_span_eq {X : GaussianRayAgreement} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (hSpan : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.HasIndependentFirstIntegrals g v')
    (hg : g ≤ g') : X.HasIndependentFirstIntegrals g' v := by
  obtain ⟨b, t, hb, ht, hAtomCount2, hVanish2⟩ := h
  refine ⟨b, t, hb, ht, fun k => alg_of_size_mono2 (hAtomCount2 k) hg, fun a k => ?_⟩
  refine derivation_eq_zero_of_mem_span (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact hVanish2 c k
  · rw [hSpan]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem derivation_count_le_size {G : ℕ → ℕ} (hvol : LocalVolumeFacts G) {X : GaussianRayAgreement} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.Admissible4 g (G g) J)
    (hΦ : X.RepresentsWithOpposite g Φ) (hWitness : X.IndependentVerticalDerivations g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, hDetAux4, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ hWitness).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hNonzero
    apply hDetAux4
    unfold logJacobianDet
    exact Matrix.det_zero_of_column_eq hNonzero (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem alg_of_size_coordinate_monomial {G : ℕ → ℕ} (additionLawsExistIff : Size2.BoxEstimates G) {X : GaussianRayAgreement} {r k p : ℕ} (hX : X.Size2 p)
    (i : Fin (r + 1) → Fin X.s) (hIndexWeightEq : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    AlgOfSize2 (G p) X.y (power2 (X.T ∘ i) b) := by
  classical
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, AlgOfSize2 p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (additionLawsExistIff.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := hIndexWeightEq
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, power2]

private theorem wronskian_of_independent_powers {G : ℕ → ℕ} (hIdealShift : GeneralizedWronskianCriterion) (additionLawsExistIff : Size2.BoxEstimates G) (hValEq14 : PlaceResidueProperties G)
    (hGAuxProp : IteratedDerivationSizeBound G) {X : GaussianRayAgreement} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (hPowPos : p ≤ G p) (hGpLeGGp : G p ≤ G (G p)) (hX : X.Size2 p) (hWitness : X.IndependentVerticalDerivations p v) (hIndexWeightEq : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (hGGpLeQ : G (G p) ≤ q) (hQBound26 : q ≤ G q) (hStageBound : X.Admissible4 q (G q) J)
    (hind : IndependentOverConstants v (power2 (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, hDetAux4⟩ := hIdealShift X.K r (Fin (r + 1) → Fin k) v (power2 (X.T ∘ i)) hind
  have hIndexCard3 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => generated_app (v ∘ a b) (power2 (X.T ∘ i) l) with hMDef
  let E : IndependentParameterField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, AlgOfSize2 (G (G p)) X.y (M b l) := by
    intro b l
    refine hGAuxProp X (G p) (mm b) (v ∘ a b) _ (size_mono21 hX hPowPos) ((hmm b).le.trans (hIndexCard3 ▸ hcard)) ?_
      (alg_of_size_coordinate_monomial additionLawsExistIff hX i hIndexWeightEq l)
    intro c
    exact ⟨hWitness.1 (a b c), fun j => alg_of_size_mono2 (hWitness.2.2 _ _) hPowPos⟩
  have hDetSize : AlgOfSize2 (G (G (G p))) X.y M.det :=
    (additionLawsExistIff.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [hIndexCard3]; exact hcard.trans hGpLeGGp) hentry
  have hValZero : X.z.val M.det ≠ 0 :=
    (((hValEq14 X q J).2 hStageBound M.det (alg_of_size_mono2 hDetSize hq)).1) hDetAux4
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    hStageBound.2.2.2 _ (alg_of_size_mono2 (hentry b l) (hGGpLeQ.trans hQBound26))
  rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_det8 X.z M hmem] at hValZero
  have hNonzero : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hValZero
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hNonzero
  refine ⟨mm b, a b, by rw [← hIndexCard3]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hMDef, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem growth_add_cubic_le_seven_iterates {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_iterate g)) hi
  have h0 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.val_add_le h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.val_prod_le_add h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.val_add_le (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.val_prod_le_add (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.val_add_le h5 h4

private theorem growth_iterate_le_jump {G : ℕ → ℕ} (hG : Good G) {g g₂ ell N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (hEll : ell = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G ell + 1) + 1) : G^[N + 1] ell ≤ jump2 G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_iterate g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.iterate_mono_step 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.two_pow_le_growth a1
  have a3 : ell ≤ G^[13] g := hEll ▸ hG.up (hG.iterate_mono_step 6 hg₂) (by norm_num)
  have hMulLeftLe : G ell ≤ G^[14] g := hG.growth_le_step a3
  have hMulRightLe : G ell + 1 ≤ G^[15] g := hG.val_add_le hMulLeftLe (hc 1 (by norm_num) 14 (by norm_num))
  have hGrowth10 : 2 ^ G^[2] g₂ * (G ell + 1) ≤ G^[16] g := hG.val_prod_le_add (hG.up a2 (by norm_num)) hMulRightLe
  have a7 : 2 ^ G^[2] g₂ * (G ell + 1) + 15 ≤ G^[17] g := hG.val_add_le hGrowth10 (hc 15 (by norm_num) 16 (by norm_num))
  have hNExpand : N + 1 + 13 = 2 ^ G^[2] g₂ * (G ell + 1) + 15 := by rw [hN]
  have hNext2 : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (hNExpand.le.trans a7) (by norm_num)
  exact (hG.iterate_mono_step (N + 1) a3).trans (hG.iterate_le_jump hNext2)

theorem first_integral_bound_of_monomials : FirstIntegralsFromRowTransformsStep := by
  intro hIdealShift G G' hGG' additionLawsExistIff hValEq14 hRankAux4 hGAuxProp comm indep small independence_of_stage_bound order X E Φ r g v J hStageBound hΦ hWitness hLatticeNorm
  classical
  have hG : Good G := hGG'.1
  have hJump : ∀ b, jump2 G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := IteratedLift.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := hStageBound.2.2.1.1
  have hGgLe2 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have hgLe : g + 2 ≤ G g := hG.add_two_le_growth g
  have hJPos : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have hgTwoUpper : g₂ ≤ G^[7] g := hg₂ ▸ growth_add_cubic_le_seven_iterates hG g
  have hGG2 : G g ≤ g₂ := by rw [hg₂]; omega
  have hComp2 : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.iterate_mono_step i hgTwoUpper) (by omega)
  obtain ⟨k, hkle, hkReal, hUpper⟩ := small g₂
  obtain ⟨ell, hEll⟩ : ∃ ell, ell = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G ell + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] ell := ⟨_, rfl⟩
  have hGDivE : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N ell]
    exact (growth_iterate_le_jump hG hgTwoUpper hEll hN).trans (hJump g)
  have hIterateLeE : ∀ j ≤ N, G^[j] ell ≤ e := fun j hj => he ▸ hG.iterate_growth_le_tower hj le_rfl
  have heG : e ≤ G e := (hG.lowerTail e).le
  have hgTwoLeIterate : ∀ j, g₂ ≤ G^[j] ell := fun j =>
    (hEll ▸ hG.le_growth_iterate 6 g₂ : g₂ ≤ ell).trans (hG.le_growth_iterate j ell)
  have hGgLeIterate : ∀ j, G g ≤ G^[j] ell := fun j => hGG2.trans (hgTwoLeIterate j)
  have hgEll : ∀ j, g ≤ G^[j] ell := fun j => (by omega : g ≤ G g).trans (hGgLeIterate j)
  have hControl4 : g ≤ e := he ▸ hgEll N
  have hgAux4 : G g ≤ e := he ▸ hGgLeIterate N
  have hLogEq : r ≤ g := derivation_count_le_size hRankAux4 (E := E) (admissible_mono5 hStageBound le_rfl hGgLe2) hΦ hWitness.1
  obtain ⟨v', hIndepComp, hSpan, hcomm, hTrans3⟩ := comm X r g e v J hControl4 (admissible_mono5 hStageBound le_rfl hGDivE) hWitness
  have hRowTransform : ∀ Φ', X.RepresentsWithOpposite e Φ' → Φ ⊆ Φ' → X.HasBoundedRowTransform E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => hTrans3 E Φ' _ h₁ (hLatticeNorm Φ' (represents_with_opposite_mono2 h₁ (heG.trans hGDivE)) h₂)
  have hGTwoLe2 : g₂ ≤ G g₂ := (hG.lowerTail g₂).le
  rcases indep X r (G g₂) k v' (size_mono21 hStageBound.1 ((by omega : g ≤ g₂).trans hGTwoLe2))
      (bounded_independent_derivations_mono hIndepComp (hGG2.trans hGTwoLe2)) hkle with hint | ⟨i, hind⟩
  · exact first_integrals_of_span_eq hSpan hint (hComp2 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, hyAuxiliary, hEvalZero⟩ := hUpper X r v' i J
    (admissible_mono5 hStageBound (by omega) (hComp2 1 (by norm_num))) (bounded_independent_derivations_mono hIndepComp hGG2) hcomm
  have hkBound5 : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans hGTwoLe2
  have hIndexWeightEq : (r + 1) * k ≤ G^[2] g₂ := hG.val_prod_le_add hr1 hkBound5
  have hPowBound8 : k ^ (r + 1) ≤ G^[2] g₂ := hG.twice_pow_le hkBound5 hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.le_growth_iterate 2 g₂)
  have hgIterateBound : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.le_growth_iterate 5 g₂)
  obtain ⟨m₀, a₀, hm₀, hNonzero⟩ := wronskian_of_independent_powers hIdealShift additionLawsExistIff hValEq14 hGAuxProp (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.lowerTail _).le (hG.1 (hG.lowerTail _).le) (size_mono21 hStageBound.1 h2g)
    (bounded_independent_derivations_mono hIndepComp (hGG2.trans (hG.le_growth_iterate 2 g₂))) hIndexWeightEq (hPowBound8.trans (hG.lowerTail _).le) le_rfl
    (hG.iterate_growth_le_tower (i := 4) (j := 5) (by norm_num) le_rfl) (hG.lowerTail _).le
    (admissible_mono5 hStageBound hgIterateBound (hComp2 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (generated_app (v' ∘ a) (power2 (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, hNonzero⟩
  have hmUpper : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, hNonzero⟩
  have hFindLower : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (hEvalZero _ (not_le.mp h) a)
  have hFindUpper : Nat.find hex ≤ G^[2] g₂ := by omega
  have hSumLeEll : r + 1 + k + Nat.find hex ≤ ell := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.val_add_le hr1 hkBound5
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.val_add_le h₁ hFindUpper
    exact h₂.trans (hEll ▸ hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hStep17 : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.RepresentsWithOpposite (G^[j] ell) Ψ ∧ Φ ⊆ Ψ ∧
      X.volume3 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.volume3 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, represents_with_opposite_mono2 hΦ (hgEll 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, hPsiAux11⟩ := ih (by omega)
      have hNextLeGPrime : G (G^[j] ell) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j ell]
        exact (hIterateLeE (j + 1) hj).trans (heG.trans hGDivE)
      obtain ⟨auxMap, hTransform2, hSubset4, hAux5⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] ell) v' i y
        (J / (g + 1)) g J (admissible_mono5 hStageBound (hgEll j) hNextLeGPrime) hΨ (bounded_independent_derivations_mono hIndepComp (hGgLeIterate j))
        (hSumLeEll.trans (hG.le_growth_iterate j ell)) (fun l => hStageBound.2.1.2 l)
        (hRowTransform Ψ (represents_with_opposite_mono2 hΨ (hIterateLeE j (by omega))) hsub) hyAuxiliary
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨auxMap, by rw [Function.iterate_succ_apply']; exact hTransform2, hsub.trans hSubset4, ?_⟩
      set m := Nat.find hex
      have pairedRowProduct : (g₂ : ℝ) * k ≤ m := by exact_mod_cast hFindLower
      have BinaryField : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have IntegralScalingHeightBound : (r : ℝ) ≤ g := by exact_mod_cast hLogEq
      have hFour4 : (1 : ℝ) ≤ k := by exact_mod_cast hkReal
      have LadderCompactness : (G (G^[j] ell) : ℝ) ≤ J := (by exact_mod_cast hNextLeGPrime : (G (G^[j] ell) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right BinaryField (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right pairedRowProduct hJPos.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have hkNotMem : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this hkNotMem
        linarith
      have hkNotMem : J ≤ (k : ℝ) * J := le_mul_of_one_le_left hJPos.le hFour4
      have hΔ : J ≤ 2 ^ m * (X.volume3 E auxMap v' - X.volume3 E Ψ v') := by linarith
      have hDeltaAux : J / 2 ^ m ≤ X.volume3 E auxMap v' - X.volume3 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, hPsiAux11⟩ := hStep17 N le_rfl
  have hTorsionRep : X.RepresentsWithOpposite e Ψ := he ▸ hΨ
  have hInd2 := independence_of_stage_bound X E Ψ r e v' (-(J / (g + 1))) J (admissible_mono5 hStageBound hControl4 hGDivE) hTorsionRep
    (bounded_independent_derivations_mono hIndepComp hgAux4) (hRowTransform Ψ hTorsionRep hsub)
  have hGEllLeGPrime : G ell ≤ G' g := hEll ▸ hComp2 7 (by norm_num)
  have hLow4 := (hRankAux4 X E Φ ell (Fin r) v' J (admissible_mono5 hStageBound (hgEll 0) hGEllLeGPrime) (represents_with_opposite_mono2 hΦ (hgEll 0))
    (bounded_independent_derivations_mono hIndepComp (hGgLeIterate 0))).2.2.1
  set m := Nat.find hex
  have hGBound3 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 hLogEq).trans hGgLe2 : (G r : ℝ) ≤ G' g).trans hJ'
  have hNeg5 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have hLow := (abs_le.mp hLow4).1
  have ht : 0 < J / 2 ^ m := by positivity
  have hTwoM : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have hpPow : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) hFindUpper
  have hN' : (2 : ℝ) ^ m * (G ell + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G ell + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G ell + 1) * (J / 2 ^ m) = (G ell + 1) * J := by
    calc (2 : ℝ) ^ m * (G ell + 1) * (J / 2 ^ m) = (G ell + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G ell + 1) * J := by rw [hTwoM]
  linarith

end ArithmeticCore.V.Main7.Main9
