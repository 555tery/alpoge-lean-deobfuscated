/- Reading edition
Establishes the local volume properties of bounded derivation families: positivity,
attainment by admissible candidates, finite support of logarithms, a G′(g)·J bound, and
invariance under spanning-set changes.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.A.AdmissibleLogDerivativeVolumes
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor ProductFormulaProperties)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly (val_det8 det_mem2 mem_and_val_mul mem_and_val_add val_one2 val_zero2 val_inv_properties)
open Fintype (card)

private theorem algOfSize_mono5 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize2 g y x) : AlgOfSize2 h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans hgh, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩, he⟩

private theorem ht_nonneg7 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem locallyRealizable_mono6 {X : GaussianRayAgreement} {g h e e' : ℕ} {J : ℝ} (hgh : g ≤ h) (he : e' ≤ e)
    (hX : X.Admissible4 g e J) : X.Admissible4 h e' J := by
  obtain ⟨hS, hT, hSl, hG⟩ := hX
  have hIndexJ : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hSl.1
  have hghAux : (g : ℝ) ≤ h := Nat.cast_le.2 hgh
  have heBound2 : (e' : ℝ) ≤ e := Nat.cast_le.2 he
  unfold GaussianRayAgreement.Size2 at hS
  refine ⟨?_, ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hghAux hIndexJ),
    fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hghAux hIndexJ)⟩,
    ⟨heBound2.trans hSl.1, fun k => le_trans (mul_le_mul_of_nonneg_right heBound2 (ht_nonneg7 _)) (hSl.2 k)⟩,
    fun f hf => hG f (algOfSize_mono5 he hf)⟩
  exact ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hgh, fun j => algOfSize_mono5 hgh (hS.size.1 j),
    fun l => algOfSize_mono5 hgh (hS.size.2.1 l), fun i => algOfSize_mono5 hgh (hS.size.2.2 i)⟩

private theorem exists_coord_minor_det_ne_zero (expansion : DerivationBasisExpansion) (X : GaussianRayAgreement) {κ : Type} [Fintype κ]
    [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} (h0 : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hli : LinearIndependent X.K v) :
    ∃ σ : κ → Fin X.s, (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0 := by
  classical
  set V : Matrix κ (Fin X.s) X.K := Matrix.of fun a j => v a (X.T j) with hV
  have hAction4 : LinearIndependent X.K V.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j, ∑ a, c a * v a (X.T j) = 0 := fun j => by
      have := congrFun hc j
      simpa [hV, Matrix.row, Finset.sum_apply] using this
    have hE : (∑ a, c a • v a) = 0 := by
      have hAtZero : ∀ x ∈ X.κ, (∑ a, c a • v a) x = 0 := fun x hx => by
        rw [ArithmeticCore.V.AbcCriteria.stages2.ProductFormula4.sum_derivation_apply11]
        exact Finset.sum_eq_zero fun a _ => by rw [Derivation.smul_apply, h0 a x hx, smul_zero]
      rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨X.vertical, X.dual⟩ _ hAtZero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [ArithmeticCore.V.AbcCriteria.stages2.ProductFormula4.sum_derivation_apply11]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [hcj j, zero_smul]
    exact Fintype.linearIndependent_iff.1 hli c hE
  have hr : V.rank = card κ := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hAction4]
  obtain ⟨ι', p, hp, hSpanEq44, hLinIndep⟩ := exists_linearIndependent' X.K V.col
  have : Finite ι' := Finite.of_injective p hp
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : card ι' = card κ := by
    rw [← finrank_span_eq_card hLinIndep, hSpanEq44, ← Matrix.rank_eq_finrank_span_cols, hr]
  let eq : κ ≃ ι' := (Fintype.equivOfCardEq hcard).symm
  refine ⟨p ∘ eq, ?_⟩
  have hunit := (Matrix.linearIndependent_cols_iff_isUnit
    (A := Matrix.of fun a k => v a (X.T ((p ∘ eq) k)))).1 (hLinIndep.comp eq eq.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero

private def shiftedCoordinates (X : GaussianRayAgreement) : Fin 3 → Fin X.s → X.K
  | 0, j => X.T j
  | 1, j => 1 + X.T j
  | 2, j => 1 + (X.T j)⁻¹

private def logDerivFactor (X : GaussianRayAgreement) : Fin 3 → Fin X.s → X.K
  | 0, j => (X.T j)⁻¹
  | 1, j => (1 + X.T j)⁻¹
  | 2, j => -((X.T j)⁻¹ ^ 2) / (1 + (X.T j)⁻¹)

private theorem coordCandidate_mem (X : GaussianRayAgreement) {g : ℕ} {Φ : Finset X.K} (hΦ : X.RepresentsWithOpposite g Φ) (m : Fin 3)
    (j : Fin X.s) : shiftedCoordinates X m j ∈ Φ := by
  match m with
  | 0 => exact (hΦ.2.2 j).1
  | 1 => exact (hΦ.2.2 j).2.1
  | 2 => exact (hΦ.2.2 j).2.2

private theorem logDerivFactor_ne_zero (X : GaussianRayAgreement) {g : ℕ} {Φ : Finset X.K} (hΦ : X.RepresentsWithOpposite g Φ) (m : Fin 3)
    (j : Fin X.s) : logDerivFactor X m j ≠ 0 := by
  have h0 := hΦ.2.1 _ (hΦ.2.2 j).1
  have h1 := hΦ.2.1 _ (hΦ.2.2 j).2.1
  have h2 := hΦ.2.1 _ (hΦ.2.2 j).2.2
  match m with
  | 0 => exact inv_ne_zero h0
  | 1 => exact inv_ne_zero h1
  | 2 => exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h0))) h2

private theorem logDeriv_candidate_eq (X : GaussianRayAgreement) (d : Derivation ℚ X.K X.K) (m : Fin 3) (j : Fin X.s) :
    d (shiftedCoordinates X m j) / shiftedCoordinates X m j = logDerivFactor X m j * d (X.T j) := by
  match m with
  | 0 => simp [shiftedCoordinates, logDerivFactor, div_eq_inv_mul]
  | 1 => simp [shiftedCoordinates, logDerivFactor, div_eq_inv_mul]
  | 2 =>
    simp only [shiftedCoordinates, logDerivFactor, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
      smul_eq_mul]
    ring

private theorem logDet_candidates_ne_zero (X : GaussianRayAgreement) {g : ℕ} {Φ : Finset X.K} (hΦ : X.RepresentsWithOpposite g Φ) {κ : Type}
    [Fintype κ] [DecidableEq κ] {v : κ → Derivation ℚ X.K X.K} {σ : κ → Fin X.s}
    (hσ : (Matrix.of fun a k => v a (X.T (σ k))).det ≠ 0) (ch : κ → Fin 3) :
    logJacobianDet v (fun k => shiftedCoordinates X (ch k) (σ k)) ≠ 0 := by
  have hM : (Matrix.of fun a k => v a (shiftedCoordinates X (ch k) (σ k)) / shiftedCoordinates X (ch k) (σ k)) =
      Matrix.of fun a k => logDerivFactor X (ch k) (σ k) * (Matrix.of fun a k => v a (X.T (σ k))) a k := by
    ext a k
    simp only [Matrix.of_apply]
    exact logDeriv_candidate_eq X (v a) _ _
  rw [logJacobianDet, hM, Matrix.det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => logDerivFactor_ne_zero X hΦ _ _) hσ

private theorem exists_admissible_candidate (X : GaussianRayAgreement) (E : Finset Nat.Primes) (w : Option Nat.Primes) (j : Fin X.s)
    (h1 : X.z.val (1 + X.T j) = 1 + X.z.val (X.T j))
    (h2 : X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹) :
    ∃ m : Fin 3, X.admissibleTermAssignment E w (shiftedCoordinates X m j) := by
  rcases w with _ | q
  · exact ⟨0, fun q hq => by cases hq⟩
  · rcases ArithmeticCore.V.AbcCriteria.stages2.ProductFormula4.padic_norm_candidate_eq_one q (X.z.val (X.T j)) with h' | h' | h'
    · refine ⟨0, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [placeNorm, shiftedCoordinates, h']
    · refine ⟨1, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [placeNorm, shiftedCoordinates, h1, h']
    · refine ⟨2, fun q' hq' _ => ?_⟩
      obtain rfl := Option.some_inj.1 hq'
      simp [placeNorm, shiftedCoordinates, h2, h']

open Classical in
private def localTermValue (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) (F : κ → Φ) : ℝ :=
  placeNorm w (if ∀ k, X.admissibleTermAssignment E w (F k) then X.z.val (logJacobianDet v fun k => (F k : X.K)) else 0)

open Classical in
private theorem localVolume_eq_iSup (slot_optional_label_card_le : ProductFormulaProperties) (X : GaussianRayAgreement) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    [Fintype κ] [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes)
    (hA : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A) :
    X.localVolume E Φ v w = ⨆ F : κ → Φ, localTermValue X E Φ v w F := by
  simp only [GaussianRayAgreement.localVolume, determinantValue]
  refine iSup_congr fun F => ?_
  rw [slot_optional_label_card_le.1, localTermValue]
  congr 1
  split_ifs with h
  · rw [logJacobianDet, val_det8 X.z (Matrix.of fun a k => v a (F k) / F k) (fun a k => hA a _ (F k).2),
      ← Matrix.det_transpose (Matrix.map _ _)]
    congr 1
    ext b a
    simp [h b, GaussianRayAgreement.row]
  · obtain ⟨b, hb⟩ := not_forall.1 h
    exact Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]

private theorem placeNorm_nonneg (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) (x : ℚ) : 0 ≤ placeNorm w x := by
  rw [← slot_optional_label_card_le.1]
  exact AbsoluteValue.nonneg _ _

private theorem placeNorm_mul (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) (x y : ℚ) :
    placeNorm w (x * y) = placeNorm w x * placeNorm w y := by
  rw [← slot_optional_label_card_le.1, ← slot_optional_label_card_le.1, ← slot_optional_label_card_le.1, map_mul]

private theorem placeNorm_pos (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < placeNorm w x := by
  rw [← slot_optional_label_card_le.1]
  exact (stageFactor w).pos hx

private theorem placeNorm_zero (slot_optional_label_card_le : ProductFormulaProperties) (w : Option Nat.Primes) : placeNorm w 0 = 0 := by
  rw [← slot_optional_label_card_le.1]
  exact map_zero _

private theorem localVolume_facts (slot_optional_label_card_le : ProductFormulaProperties) (expansion : DerivationBasisExpansion) {G G' : ℕ → ℕ}
    (lift21 : Lift G G') (sizes : Size2.BoxEstimates G) (values : PlaceResidueProperties G) (derivFacts : BoundedDerivationFacts G) (X : GaussianRayAgreement)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (J : ℝ) (hX : X.Admissible4 g (G' g) J) (hΦ : X.RepresentsWithOpposite g Φ)
    (hWitness : X.IndependentVerticalDerivations g v) :
    (∀ f : κ → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ∈ X.z.A) ∧
    (∀ w, 0 < X.localVolume E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) ∧ logJacobianDet v f ≠ 0 ∧
        X.localVolume E Φ v w = placeNorm w (X.z.val (logJacobianDet v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) → placeNorm w (X.z.val (logJacobianDet v f)) ≤
        X.localVolume E Φ v w) ∧
    (Function.support fun w => Real.log (X.localVolume E Φ v w)).Finite ∧ |X.volume3 E Φ v| ≤ G' g * J := by
  classical
  have hG : Good G := lift21.1
  have hIndexJ : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hX.2.2.1.1
  have hS : Sized2 g X.toDerivationFrame X.y X.c X.w := hX.1
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have hIndexCardLe : card κ ≤ X.s := (derivFacts X g κ v hX.1 hWitness).1
  let B : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }
  have hentry : ∀ a, ∀ f ∈ Φ, AlgOfSize2 (G^[3] g) X.y (v a f / f) := by
    intro a f hf
    have hfNeZero2 : AlgOfSize2 g X.y f := hΦ.1.2 f hf
    have hf1 : AlgOfSize2 (G g) X.y f := algOfSize_mono5 (hG.lowerTail g).le hfNeZero2
    have hd : AlgOfSize2 (G g) X.y (v a f) := (derivFacts X g κ v hX.1 hWitness).2.1 a f hfNeZero2
    have hi : AlgOfSize2 (G (G g)) X.y f⁻¹ := (sizes.1 B (G g) f f hf1 hf1).2.2.2.1
    have hd' : AlgOfSize2 (G (G g)) X.y (v a f) := algOfSize_mono5 (hG.lowerTail _).le hd
    rw [div_eq_mul_inv]
    exact (sizes.1 B (G (G g)) (v a f) f⁻¹ hd' hi).2.1
  have hEvalSize : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → AlgOfSize2 (G^[4] g) X.y (logJacobianDet v f) := fun f hf =>
    (sizes.2.1 B (G^[3] g) κ).2 (Matrix.of fun a k => v a (f k) / f k)
      ((hIndexCardLe.trans hsg).trans (hG.le_growth_iterate 3 g)) fun a k => hentry a (f k) (hf k)
  have hMemAlgebra : ∀ x, ∀ i ≤ 99, AlgOfSize2 (G^[i] g) X.y x → x ∈ X.z.A := fun x i hi hx =>
    hX.2.2.2 x (algOfSize_mono5 (lift21.le le_rfl hi) hx)
  have hLogDerivMem2 : ∀ a, ∀ f ∈ Φ, v a f / f ∈ X.z.A := fun a f hf =>
    hMemAlgebra _ 3 (by norm_num) (hentry a f hf)
  have hTupleMem : ∀ f : κ → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ∈ X.z.A := fun f hf =>
    hMemAlgebra _ 4 (by norm_num) (hEvalSize f hf)
  have hGPrime2 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hStageBound : X.Admissible4 (G^[4] g) (G (G^[4] g)) J :=
    locallyRealizable_mono6 (hG.le_growth_iterate 4 g) (lift21.le (le_of_eq hGPrime2) (by norm_num)) hX
  have hValEq14 := (values X (G^[4] g) J).2 hStageBound
  have hT : ∀ j, X.z.val (1 + X.T j) = 1 + X.z.val (X.T j) ∧
      X.z.val (1 + (X.T j)⁻¹) = 1 + (X.z.val (X.T j))⁻¹ := fun j => by
    have hT4 := X.mem.2.2 j
    have hT0 : X.z.val (X.T j) ≠ 0 :=
      (hValEq14 _ (algOfSize_mono5 (hG.le_growth_iterate 4 g) (hΦ.1.2 _ (hΦ.2.2 j).1))).1 (hΦ.2.1 _ (hΦ.2.2 j).1)
    obtain ⟨hiAux, hiv⟩ := val_inv_properties X.z X.isLocal hT4 hT0
    refine ⟨by rw [mem_and_val_add X.z X.z.A.one_mem hT4, val_one2], ?_⟩
    rw [mem_and_val_add X.z X.z.A.one_mem hiAux, val_one2, hiv]
  obtain ⟨σ, hσ⟩ := exists_coord_minor_det_ne_zero expansion X hWitness.1 hWitness.2.1
  have hpos : ∀ w, ∃ F : κ → Φ, (∀ k, X.admissibleTermAssignment E w (F k)) ∧
      X.z.val (logJacobianDet v fun k => (F k : X.K)) ≠ 0 := fun w => by
    choose m hm using fun j => exists_admissible_candidate X E w j (hT j).1 (hT j).2
    have hf : ∀ k, shiftedCoordinates X (m (σ k)) (σ k) ∈ Φ := fun k => coordCandidate_mem X hΦ _ _
    exact ⟨fun k => ⟨shiftedCoordinates X (m (σ k)) (σ k), hf k⟩, fun k => hm _,
      (hValEq14 _ (hEvalSize _ hf)).1 (logDet_candidates_ne_zero X hΦ hσ fun k => m (σ k))⟩
  have hvol := fun w => localVolume_eq_iSup slot_optional_label_card_le X E Φ v w hLogDerivMem2
  have hbdd : ∀ w, BddAbove (Set.range (localTermValue X E Φ v w)) := fun w => (Set.finite_range _).bddAbove
  have hMin2 : ∀ w (F : κ → Φ), (∀ k, X.admissibleTermAssignment E w (F k)) →
      localTermValue X E Φ v w F = placeNorm w (X.z.val (logJacobianDet v fun k => (F k : X.K))) := fun w F h => by
    simp only [localTermValue, h, implies_true, ↓reduceIte]
  have hlocal : ∀ w, 0 < X.localVolume E Φ v w ∧ ∃ F : κ → Φ, (∀ k, X.admissibleTermAssignment E w (F k)) ∧
      X.z.val (logJacobianDet v fun k => (F k : X.K)) ≠ 0 ∧
      X.localVolume E Φ v w = placeNorm w (X.z.val (logJacobianDet v fun k => (F k : X.K))) := fun w => by
    obtain ⟨F₀, hF₀, hPrimPartAux⟩ := hpos w
    have hlt : 0 < X.localVolume E Φ v w := by
      rw [hvol w]
      exact lt_of_lt_of_le (by rw [hMin2 w F₀ hF₀]; exact placeNorm_pos slot_optional_label_card_le w hPrimPartAux) (le_ciSup (hbdd w) F₀)
    refine ⟨hlt, ?_⟩
    have : Nonempty (κ → Φ) := ⟨F₀⟩
    obtain ⟨F, hF⟩ := exists_eq_ciSup_of_finite (f := localTermValue X E Φ v w)
    have hVolEq2 : X.localVolume E Φ v w = localTermValue X E Φ v w F := by rw [hvol w, hF]
    have hFa : ∀ k, X.admissibleTermAssignment E w (F k) := by
      by_contra hn
      have h0 : localTermValue X E Φ v w F = 0 := by simp only [localTermValue, hn, ↓reduceIte, placeNorm_zero slot_optional_label_card_le]
      rw [hVolEq2, h0] at hlt
      exact lt_irrefl _ hlt
    refine ⟨F, hFa, fun h0 => ?_, by rw [hVolEq2, hMin2 w F hFa]⟩
    rw [hVolEq2, hMin2 w F hFa, h0, placeNorm_zero slot_optional_label_card_le] at hlt
    exact lt_irrefl _ hlt
  have hHalfBound2 : ∀ w, 0 < X.localVolume E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) ∧
      logJacobianDet v f ≠ 0 ∧ X.localVolume E Φ v w = placeNorm w (X.z.val (logJacobianDet v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment E w (f k)) → placeNorm w (X.z.val (logJacobianDet v f)) ≤
        X.localVolume E Φ v w := fun w => by
    obtain ⟨hlt, F, hFa, hF0, hVolEq2⟩ := hlocal w
    refine ⟨hlt, ⟨fun k => F k, fun k => ⟨(F k).2, hFa k⟩, fun h0 => hF0 (by rw [h0, val_zero2]), hVolEq2⟩, ?_⟩
    intro f hf
    rw [hvol w]
    refine le_ciSup_of_le (hbdd w) (fun k => ⟨f k, (hf k).1⟩) ?_
    rw [hMin2 w _ fun k => (hf k).2]
  let N : Finset (κ → Φ) := Finset.univ.filter fun F => X.z.val (logJacobianDet v fun k => (F k : X.K)) ≠ 0
  obtain ⟨hfin, hsum, hbound⟩ := ArithmeticCore.V.AbcCriteria.stages2.ProductFormula4.log_sum_bound_of_finite_choices N
    (fun w => X.localVolume E Φ v w) (fun _ => 1) (fun w => X.localVolume E Φ v w)
    (fun F w => placeNorm w (X.z.val (logJacobianDet v fun k => (F k : X.K))))
    (fun F => 2 * ht (X.z.val (logJacobianDet v fun k => (F k : X.K))))
    (fun w => (one_mul _).symm) (fun _ => one_pos) (fun w => (hlocal w).1)
    (fun w => by
      obtain ⟨-, F, -, hF0, hVolEq2⟩ := hlocal w
      exact ⟨F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hF0⟩, hVolEq2⟩)
    (by simp) (by simp)
    (fun F hF => (slot_optional_label_card_le.2.2 _ (Finset.mem_filter.1 hF).2).1)
    (fun F hF => (slot_optional_label_card_le.2.2 _ (Finset.mem_filter.1 hF).2).2.2)
  refine ⟨hTupleMem, hHalfBound2, hfin, ?_⟩
  have hx : card (κ → Φ) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_coe]
    exact hG.twice_pow_le (i := 0) hΦ.1.1 (hIndexCardLe.trans hsg)
  have h2 : 2 ≤ G^[5] g := by have := hG.add_le_iterate 5 g; omega
  have hProdBound : card (κ → Φ) * (2 * G^[5] g) ≤ G' g :=
    lift21.le (hG.val_prod_le_add (i := 6) (hG.up hx (by norm_num)) (hG.val_prod_le_add (i := 5) h2 le_rfl)) (by norm_num)
  have hHeight : ∀ F ∈ N, 2 * ht (X.z.val (logJacobianDet v fun k => (F k : X.K))) ≤ 2 * ((G^[5] g : ℕ) * J) := by
    intro F _
    have := (hValEq14 _ (hEvalSize _ fun k => (F k).2)).2.1
    rw [hGPrime2] at this
    linarith
  calc |X.volume3 E Φ v| = |∑ᶠ w, Real.log (X.localVolume E Φ v w)| := rfl
    _ ≤ ∑ F ∈ N, 2 * ht (X.z.val (logJacobianDet v fun k => (F k : X.K))) := hbound
    _ ≤ ∑ F ∈ N, 2 * ((G^[5] g : ℕ) * J) := Finset.sum_le_sum hHeight
    _ = N.card * (2 * ((G^[5] g : ℕ) * J)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ card (κ → Φ) * (2 * ((G^[5] g : ℕ) * J)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_univ N)
    _ = ((card (κ → Φ) * (2 * G^[5] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ G' g * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hProdBound) hIndexJ

private theorem logDet_change_of_basis {K : Type} [Field K] [CharZero K] {κ κ' : Type} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (u : κ' → Derivation ℚ K K) (v : κ → Derivation ℚ K K) (e : κ' ≃ κ)
    (C : κ' → κ → K) (hC : ∀ a', ∑ a, C a' a • v a = u a') (f : κ' → K) :
    logJacobianDet u f = (Matrix.of fun a' b' => C a' (e b')).det * logJacobianDet v (f ∘ e.symm) := by
  have hM : (Matrix.of fun a' i => u a' (f i) / f i) =
      (Matrix.of fun a' b' => C a' (e b')) * Matrix.of fun b' i => v (e b') (f i) / f i := by
    ext a' i
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hC a', ArithmeticCore.V.AbcCriteria.stages2.ProductFormula4.sum_derivation_apply11, Finset.sum_div]
    refine (Fintype.sum_equiv e _ _ fun b' => ?_).symm
    rw [Derivation.smul_apply, smul_eq_mul]
    ring
  have hN : (Matrix.of fun b' i => v (e b') (f i) / f i).det = logJacobianDet v (f ∘ e.symm) := by
    rw [logJacobianDet, ← Matrix.det_submatrix_equiv_self e.symm (Matrix.of fun b' i => v (e b') (f i) / f i)]
    congr 1
    ext a k
    simp
  rw [logJacobianDet, hM, Matrix.det_mul, hN]

private theorem volume_le_of_span_eq (slot_optional_label_card_le : ProductFormulaProperties) (expansion : DerivationBasisExpansion) {G G' : ℕ → ℕ}
    (lift21 : Lift G G') (sizes : Size2.BoxEstimates G) (values : PlaceResidueProperties G) (derivFacts : BoundedDerivationFacts G) (X : GaussianRayAgreement)
    (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (u : κ' → Derivation ℚ X.K X.K) (J : ℝ)
    (hX : X.Admissible4 g (G' g) J) (hΦ : X.RepresentsWithOpposite g Φ) (hWitness : X.IndependentVerticalDerivations g v) (hu : X.IndependentVerticalDerivations g u)
    (hSpanEq44 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v)) :
    X.volume3 E Φ u ≤ X.volume3 E Φ v := by
  classical
  obtain ⟨hAv, hvProp, hInvSize3, -⟩ := localVolume_facts slot_optional_label_card_le expansion lift21 sizes values derivFacts X E Φ g v J hX hΦ hWitness
  obtain ⟨-, hNondegL2, hLimitAux3, -⟩ := localVolume_facts slot_optional_label_card_le expansion lift21 sizes values derivFacts X E Φ g u J hX hΦ hu
  have hcard : card κ' = card κ := by
    have h := congrArg (fun W : Submodule X.K (Derivation ℚ X.K X.K) => finrank X.K W) hSpanEq44
    simp only [finrank_span_eq_card hu.2.1, finrank_span_eq_card hWitness.2.1] at h
    exact h
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard
  have hmem : ∀ a', ∃ c : κ → X.K, ∑ a, c a • v a = u a' := fun a' =>
    (Submodule.mem_span_range_iff_exists_fun X.K).1 (hSpanEq44 ▸ Submodule.subset_span ⟨a', rfl⟩)
  choose C hC using hmem
  have hCSize : ∀ a' a, AlgOfSize2 (G g) X.y (C a' a) := fun a' =>
    (derivFacts X g κ v hX.1 hWitness).2.2.1 (C a') fun i => by rw [hC a']; exact hu.2.2 a' i
  have hCA : ∀ a' a, C a' a ∈ X.z.A := fun a' a =>
    hX.2.2.2 _ (algOfSize_mono5 (lift21.le (i := 1) le_rfl (by norm_num)) (hCSize a' a))
  have hDetAux5 := det_mem2 X.z (Matrix.of fun a' b' => C a' (e b')) fun a' b' => hCA a' (e b')
  set c : ℚ := X.z.val (Matrix.of fun a' b' => C a' (e b')).det with hc
  have hlocal : ∀ w, X.localVolume E Φ u w ≤ placeNorm w c * X.localVolume E Φ v w ∧ c ≠ 0 := fun w => by
    obtain ⟨hlt, ⟨f, hf, -, hfv⟩, -⟩ := hNondegL2 w
    have hfe : ∀ k, (f ∘ e.symm) k ∈ Φ ∧ X.admissibleTermAssignment E w ((f ∘ e.symm) k) := fun k => hf (e.symm k)
    have hValEq14 : X.z.val (logJacobianDet u f) = c * X.z.val (logJacobianDet v (f ∘ e.symm)) := by
      rw [logDet_change_of_basis u v e C hC f, mem_and_val_mul X.z hDetAux5 (hAv _ fun k => (hfe k).1)]
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hfv, hValEq14, placeNorm_mul slot_optional_label_card_le]
      exact mul_le_mul_of_nonneg_left ((hvProp w).2.2 _ hfe) (placeNorm_nonneg slot_optional_label_card_le w c)
    · rw [hfv, hValEq14, h0, zero_mul, placeNorm_zero slot_optional_label_card_le] at hlt
      exact lt_irrefl _ hlt
  have hc0 : c ≠ 0 := (hlocal none).2
  obtain ⟨hSupport24, hSumNonneg24, -⟩ := slot_optional_label_card_le.2.2 c hc0
  have hle : (fun w => Real.log (X.localVolume E Φ u w)) ≤
      fun w => Real.log (placeNorm w c) + Real.log (X.localVolume E Φ v w) := fun w => by
    dsimp only
    rw [← Real.log_mul (placeNorm_pos slot_optional_label_card_le w hc0).ne' (hvProp w).1.ne']
    exact Real.log_le_log (hNondegL2 w).1 (hlocal w).1
  calc X.volume3 E Φ u = ∑ᶠ w, Real.log (X.localVolume E Φ u w) := rfl
    _ ≤ ∑ᶠ w, (Real.log (placeNorm w c) + Real.log (X.localVolume E Φ v w)) :=
        finsum_le_finsum hLimitAux3 ((hSupport24.union hInvSize3).subset (Function.support_add _ _)) hle
    _ = ∑ᶠ w, Real.log (placeNorm w c) + ∑ᶠ w, Real.log (X.localVolume E Φ v w) := finsum_add_distrib hSupport24 hInvSize3
    _ = X.volume3 E Φ v := by rw [hSumNonneg24, zero_add]; rfl

theorem local_volume_statement_holds : LocalVolumeStatement := by
  intro slot_optional_label_card_le expansion G G' lift21 sizes values derivFacts X E Φ g κ _ _ v J hX hΦ hWitness
  obtain ⟨-, h1, h2, h3⟩ := localVolume_facts slot_optional_label_card_le expansion lift21 sizes values derivFacts X E Φ g v J hX hΦ hWitness
  refine ⟨h1, h2, h3, fun κ' _ _ v' hv' hSpanEq44 => le_antisymm ?_ ?_⟩
  · exact volume_le_of_span_eq slot_optional_label_card_le expansion lift21 sizes values derivFacts X E Φ g v v' J hX hΦ hWitness hv' hSpanEq44
  · exact volume_le_of_span_eq slot_optional_label_card_le expansion lift21 sizes values derivFacts X E Φ g v' v J hX hΦ hv' hWitness hSpanEq44.symm

end ArithmeticCore.V.Main7.stages2
