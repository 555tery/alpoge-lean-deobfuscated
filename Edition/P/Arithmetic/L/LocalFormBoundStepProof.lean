/- Reading edition
Collects valuation identities for points, homogeneity scaling and integrality of
polynomial values, then bounds local divisorial form terms by place contributions to prove
the local form bound step.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds ArithmeticCore.ProofSteps Real

namespace LocalFormBoundStep

private theorem val_pow_of_mem5 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_eq_phi_of_mem23 z ha, val_eq_phi_of_mem23 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem val_zero3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem23 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem23 z z.A.one_mem]
  exact map_one z.φ

private theorem val_inv_of_mem2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := mem_and_val_mul z ha hi
  rw [mul_inv_cancel₀ h0, val_one3] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem place_norm_pow2 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem aeval_mul_of_is_homogeneous13 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem bounded_x_pow_of_le {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : Bounded2 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem aeval_mem_of_forall_mem3 {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem one_le_valuation_inv_of_mem2 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem valuation_eq_one_of_mem_of_inv_mem9 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using one_le_valuation_inv_of_mem2 O hi (inv_ne_zero h0)

private theorem exists_log_jacobian_valuation_bound {P : Pair} {m k : ℕ} {f : P.K} (hf : IsDivisorialForm2 P m k f) (hfNeZero2 : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : IsDivisorial2 ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.logJacobian2 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.logJacobian2 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, hIndexJ, hc, hu⟩ := hf O b hO ht
  refine ⟨u, hIndexJ, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.logJacobian2 u ^ m) ≠ 0 :=
    div_ne_zero hfNeZero2 (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hIndexJ))
  have he : P.x b ^ k / f * P.logJacobian2 u ^ m = (f / (P.x b ^ k * P.logJacobian2 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact one_le_valuation_inv_of_mem2 O hc hc0

private theorem non_unit_log_norm_le_chart_place_log_weight (hPL : ProductFormulaProperties) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : IndexSet F) (h : ¬ ∃ v, w = .inr v ∧ ¬ importedCharts.IsBadFinitePlace P y v) :
    nonUnitLogNorm w c ≤ chartPlaceLogWeight P y w := by
  have hn : 0 ≤ w.logNorm2 := ((hPL F).2.1 w 1 1).2.2.1
  have hc : nonUnitLogNorm w c ≤ w.logNorm2 := by
    unfold nonUnitLogNorm; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : chartPlaceLogWeight P y (.inl v) ≥ 0 := by
      unfold chartPlaceLogWeight; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show IndexSet.logNorm2 (Sum.inl v : IndexSet F) = 0 from rfl).le.trans h0)
  · have hm : importedCharts.IsBadFinitePlace P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold chartPlaceLogWeight
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

end LocalFormBoundStep

open LocalFormBoundStep in
theorem local_form_bound_step : EffectiveTranscendence.LocalFormBoundStep := by
  intro hPL a G G' hEnergy hPIn hLog hWeight3 g j s N E P T m k r f hFewOpt hPartitionAux hT hDiv hfNeZero2 hs F _ _ z w hz
  have hG := hEnergy.1
  have hBControl := hPartitionAux.1
  have hPartition7 := hPartitionAux.2.1
  have hFrameEstimate := (hPIn g P T m k r f hFewOpt hPartitionAux hT).1
  let B : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hBControl.2.1⟩
  have hMAux8 := hG.independence3
  have law := hG.field P.K P.n (P.x ∘ T) hFewOpt.1 hFewOpt.2.1
  have hTopLeftEq3 : a + g + 2 ≤ G g := hG.val_add_le g
  have c0 : g ≤ G g := by omega
  have c1 : G g ≤ G (G g) := hG.mono c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.mono c1
  have hComp2 : G^[j + 1] (G (G (G g))) ≤ s := by
    have e : G^[j + 1] (G (G (G g))) = G^[j + 1 + 3] g := by rw [Function.iterate_add_apply]; rfl
    rw [e]
    exact (hEnergy.iterate_growth_le_tower (by omega) g).trans hs
  have hAuxBound2 : G (G (G g)) ≤ s := (hG.le_growth_iterate (j + 1) _).trans hComp2
  have hsAux : G (G (G (G g))) ≤ s :=
    (hG.iterate_mono_in_count (i := 1) (j := j + 1) (by omega) le_rfl).trans hComp2
  have hA : ∀ {t : ℕ} {x : P.K}, t ≤ G (G (G g)) → AlgOfSize2 t (P.x ∘ T) x → x ∈ z.A :=
    fun ht hx => hz.generic2 _ (alg_of_size_mono2 (ht.trans hAuxBound2) hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by have := hFewOpt.2.2; omega
  have hm1 : m ≤ G (G (G g)) := by omega
  have hcard : ∀ c, c ≤ P.M + 1 + 1 → c ≤ (a + 2) ^ 2 := fun c hc =>
    (show c ≤ a + 2 by have := hFewOpt.2.2; omega).trans (Nat.le_self_pow (by norm_num) _)
  have hxs : ∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b) := hBControl.2.2.1
  have hInvVal : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (hMAux8 B g _ _ (hxs b) (hxs b)).2.2.2.1
  have htSpec : ∀ b j, AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (hMAux8 B (G g) _ _ (alg_of_size_mono2 c0 (hxs j)) (hInvVal b)).2.1
  have hInvSize3 : ∀ i, AlgOfSize2 (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (hMAux8 B (G g) _ _ (hFrameEstimate i) (hFrameEstimate i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine law.quot (G g) (Option (Fin (P.M + 1))) (fun o => o.elim (f i) P.x) _
      (by rw [Fintype.card_option, Fintype.card_fin]; exact hcard _ le_rfl) ?_ ?_
    · intro o; cases o with
      | none => exact hFrameEstimate i
      | some c => exact alg_of_size_mono2 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, bounded_x_pow_of_le _ (by omega), bounded_x_pow_of_le _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have hXInvMem : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (hInvVal b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (hFrameEstimate i)
  have hInvMem19 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (hInvSize3 i)
  have hl := (hPL F).1 w
  have hBounded3 := (hPL F).2.1 w
  have hNormZero2 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have hNormPos9 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hNormZero2 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨prodB, hNonneg6⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x prodB)) := fun b => by
    rw [hNonneg6]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x prodB)) := by
    have := hle 0
    rwa [P.x_zero, val_one3, ← pow_zero (1 : F), place_norm_pow2 hPL, pow_zero] at this
  have hNormXPos : 0 < w.norm (z.val (P.x prodB)) := zero_lt_one.trans_le hb01
  obtain ⟨one_le_I_two, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact hfNeZero2 (funext h)
  haveI : Nonempty (Fin r) := ⟨one_le_I_two⟩
  obtain ⟨i0, hiBound3⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have hFlatBound2 : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [hiBound3]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have hValNe4 : z.val (f one_le_I_two) ≠ 0 := by
    have h := mem_and_val_mul z (hfA one_le_I_two) (hInvMem19 one_le_I_two)
    rw [mul_inv_cancel₀ hi1, val_one3] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have hNormFPos : 0 < w.norm (z.val (f i0)) := (hNormPos9 _ hValNe4).trans_le (hFlatBound2 one_le_I_two)
  have hValFNe : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at hNormFPos; exact lt_irrefl _ hNormFPos
  have hStageNeZero : f i0 ≠ 0 := fun h => hValFNe (by rw [h, val_zero3])
  obtain ⟨scaleK, hbSq⟩ : ∃ scaleK, scaleK = P.x prodB ^ k / f i0 := ⟨_, rfl⟩
  have hQuotNe2 : scaleK ≠ 0 := by rw [hbSq]; exact div_ne_zero (pow_ne_zero _ (P.x_ne prodB)) hStageNeZero
  have hAlgSize3 : AlgOfSize2 (G (G g)) (P.x ∘ T) scaleK := hbSq ▸ hbs prodB i0 hStageNeZero
  have hValEq18 : z.val scaleK = z.val (P.x prodB) ^ k * (z.val (f i0))⁻¹ := by
    rw [hbSq, div_eq_mul_inv, mem_and_val_mul z (z.A.pow_mem (hxA prodB) k) (hInvMem19 i0), val_pow_of_mem5 z (hxA prodB),
      val_inv_of_mem2 z (hfA i0) (hInvMem19 i0) hStageNeZero]
  have hNormEq16 : w.norm (z.val scaleK) = w.norm (z.val (P.x prodB)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [hValEq18, (hl _ _).1, place_norm_pow2 hPL, (hl _ 1).2.1]
  have hNormValPos : 0 < w.norm (z.val scaleK) := by rw [hNormEq16]; positivity
  have hAux : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val scaleK)) := by
    rw [← hNonneg6, ← hiBound3, hNormEq16, log_mul (pow_ne_zero _ hNormXPos.ne') (inv_ne_zero hNormFPos.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x prodB := ⟨_, rfl⟩
  have derivation_kernel_bound : ∀ j, t j = P.x j / P.x prodB := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => derivation_kernel_bound j ▸ hA (by omega) (htSpec prodB j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x prodB))⁻¹ := fun j => by
    rw [derivation_kernel_bound, div_eq_mul_inv, mem_and_val_mul z (hxA j) (hXInvMem prodB), val_inv_of_mem2 z (hxA prodB) (hXInvMem prodB) (P.x_ne prodB)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one hNormXPos]
    exact hle j
  have hDivEq2 := fun O hO (hOAux : ∀ j, t j ∈ O) =>
    exists_log_jacobian_valuation_bound (hDiv i0) hStageNeZero prodB O hO (fun j => derivation_kernel_bound j ▸ hOAux j)
  have hB1 : 1 ≤ w.bound N := (hBounded3 N 1).1
  have hLogB : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hLogN : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have hLBound : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((j : ℝ) + 1) := div_nonneg hLogN (by positivity)
  by_cases hCases : ∃ v, w = .inr v ∧ ¬ importedCharts.IsBadFinitePlace P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := hCases
    have hInf : chartPlaceLogWeight P (z.val ∘ P.x) w = 0 := by
      unfold chartPlaceLogWeight
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [importedCharts.IsBadFinitePlace, not_forall, not_exists, not_lt] at hnm
    obtain ⟨rankIndex, hj⟩ := hnm
    obtain ⟨h, hHAux6⟩ : ∃ h, h = aeval t (P.g rankIndex) := ⟨_, rfl⟩
    have hhMem := aeval_mem_and_val_eq5 z t htA (P.g rankIndex)
    rw [← hHAux6] at hhMem
    have hValH : z.val h = (z.val (P.x prodB))⁻¹ ^ P.deg rankIndex * aeval (fun b => z.val (P.x b)) (P.g rankIndex) := by
      rw [hhMem.2, ← aeval_mul_of_is_homogeneous13 (P.homogeneous rankIndex)]
      have hFun : (fun l => z.val (t l)) = fun i => (z.val (P.x prodB))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [hFun]
    have hNormStep : 1 ≤ w.norm (z.val h) := by
      rw [hValH, (hl _ _).1, place_norm_pow2 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos hNormXPos _), hwv]
      simp only [IndexSet.norm]
      exact hj prodB
    have hhNonneg2 : h ≠ 0 := fun h0 => by
      rw [h0, val_zero3, (hl 0 0).2.2.2.1.2 rfl] at hNormStep; exact absurd hNormStep (by norm_num)
    have hAlgInv2 : AlgOfSize2 (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine law.quot (G (G g)) (Fin (P.M + 1)) t h⁻¹
        (by rw [Fintype.card_fin]; exact hcard _ (by omega)) (fun l => derivation_kernel_bound l ▸ htSpec prodB l) ⟨X 0 ^ 0, P.g rankIndex,
        bounded_x_pow_of_le _ (Nat.zero_le _), polynomial_bound_mono (c0.trans c1) (hBControl.2.2.2 rankIndex), hHAux6 ▸ hhNonneg2, ?_⟩
      rw [← hHAux6, mul_inv_cancel₀ hhNonneg2]; simp
    have hInvMem27 : h⁻¹ ∈ z.A := hA le_rfl hAlgInv2
    have hNormInvLe : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [val_inv_of_mem2 z hhMem.1 hInvMem27 hhNonneg2, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ hNormStep
    obtain ⟨t', htPrimeNe, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have hIndepAux : isUnitStepSetup (G (G (G g))) P T m t' scaleK := by
      refine ⟨pair_bounded_mono (c0.trans (c1.trans c2)) hBControl, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        alg_of_size_mono2 c2 hAlgSize3, hQuotNe2, ?_⟩
      · rw [htPrimeNe]; exact hAlgInv2
      · rw [ht's, derivation_kernel_bound]; exact alg_of_size_mono2 c2 (htSpec prodB l)
      · intro O hO hC
        have hTMem8 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := hDivEq2 O hO hTMem8
        refine ⟨u, hu ⟨rankIndex, ?_⟩, hbSq ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x prodB) (P.g rankIndex) = h := by rw [hHAux6, htd]
        rw [hm]
        exact valuation_eq_one_of_mem_of_inv_mem9 O (hHAux6 ▸ aeval_mem_of_forall_mem3 O t hTMem8 (P.g rankIndex)) (htPrimeNe ▸ hC.2 0) hhNonneg2
    obtain ⟨u, hu, hineq⟩ := hWeight3 (G (G (G g))) j s N E P T m (P.M + 1 + 1) t' scaleK hFewOpt hIndepAux hComp2 F z w hz
      (Fin.forall_fin_succ.2 ⟨by rw [htPrimeNe]; exact hNormInvLe, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, hu, ?_⟩
    rw [hAux, hInf, add_zero]
    have hinv : log⁺ (w.norm (z.val scaleK))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (hNormZero2 (z.val scaleK))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [hNormEq16, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (hNormZero2 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hdl : (log⁺ (w.norm (z.val scaleK))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((j : ℝ) + 1) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((j : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)
    linarith
  ·
    have hIntegral10 : DivisorialJacobianSetup (G (G (G g))) P T m t fun _ : Fin 1 => scaleK :=
      ⟨pair_bounded_mono (c0.trans (c1.trans c2)) hBControl, hT, hm1,
        fun l => by rw [derivation_kernel_bound]; exact alg_of_size_mono2 c2 (htSpec prodB l), fun _ => alg_of_size_mono2 c2 hAlgSize3, ⟨0, hQuotNe2⟩,
        fun O hO hC => by obtain ⟨u, -, h1, -⟩ := hDivEq2 O hO hC.2; exact ⟨u, 0, hbSq ▸ h1⟩⟩
    obtain ⟨u, i, hu, -, hIndexJ, hineq⟩ := hLog (G (G (G g))) s N E P T m (P.M + 1) 1 t (fun _ => scaleK) hFewOpt hIntegral10 hsAux
      F z w hz hnt
    beta_reduce at hineq
    refine ⟨u, hu, ?_⟩
    rw [hAux]
    have hExpFactor := non_unit_log_norm_le_chart_place_log_weight hPL P (z.val ∘ P.x) (z.val ∘ u) w hCases
    have hJ4 : 0 < w.norm (z.val (P.logJacobian2 u)) ^ m := pow_pos (hNormPos9 _ hIndexJ) m
    have hlog := log_le_log one_pos hineq
    rw [log_one, log_mul (zero_lt_one.trans_le hB1).ne' (mul_pos hNormValPos hJ4).ne', log_mul hNormValPos.ne' hJ4.ne',
      log_pow] at hlog
    have aut_preserves_and_inverse : 0 ≤ (m : ℝ) * (chartPlaceLogWeight P (z.val ∘ P.x) w - nonUnitLogNorm w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 hExpFactor)
    have hBLe3 : 0 ≤ (m : ℝ) * log (w.bound N) := mul_nonneg (Nat.cast_nonneg m) hLogB
    have he : (m : ℝ) * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u) +
        chartPlaceLogWeight P (z.val ∘ P.x) w) + (m + 1) * log (w.bound N) = m * log (w.norm (z.val (P.logJacobian2 u))) +
        m * (chartPlaceLogWeight P (z.val ∘ P.x) w - nonUnitLogNorm w (z.val ∘ u)) + m * log (w.bound N) + log (w.bound N) := by ring
    rw [he]
    linarith

end ArithmeticCore.EffectiveTranscendence
