/- Reading edition
Constructs a regular polynomial system with nonexceptional free coordinates and combines
growth estimates with density hypotheses to obtain a point satisfying a logarithmic height
inequality.
-/

module
public import P.AdditionalResults.P.PublicDependencyExport
public import P.Consequences.R.RelativeDeterminantHeightAveraging

@[expose] public section

noncomputable section
namespace ArithmeticResults.RelativeHeightBounds
open NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open ArithmeticResults.RelativeHeightBounds.RelativeDeterminantAveraging

namespace DenseHeightBoundReduction

theorem bounded_mono17 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem bounded_X {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem coord_ne_zero_of_not_exceptional {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ Exceptional2 e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, bounded_X he i, by simp [h0]⟩

theorem exceptional_mono {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t :=
  h.elim fun H hH => ⟨H, hH.1, bounded_mono17 hH.2.1 he, hH.2.2⟩

theorem has_dense_range_antitone2 {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : HasDenseRange N T)
    (hN : N' ≤ N) : HasDenseRange N' T :=
  fun H hH hdeg => h H hH (hdeg.trans hN)

theorem regular_system_univ_zero {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    IsRegularSystemAt (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hWitness _ => funext fun l => hWitness l (Finset.mem_univ l)⟩

def gridScale (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (gridScale G g k) * G (gridScale G g k)

theorem grid_scale_monotone {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (gridScale G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show gridScale G g k ≤ 2 ^ G (gridScale G g k) * G (gridScale G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem iterate_grid_scale_add_le_lift (additionLawsExistIff : GrowthClosureProperties) (hIndexJ : IteratedLift 1 G G') (g d : ℕ) :
    G^[99] (gridScale G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, hSubEq, hGrowth, hrec, -⟩ := additionLawsExistIff G hIndexJ.1
  have hInd2 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hGrowthLe3 : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => gridScale G g k + d) (hGrowthLe3 97 (Nat.le_add_right g d)) ?_ ?_).trans (hIndexJ.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := hGrowthLe3 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := hGrowthLe3 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (hGrowth (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (hGrowth (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (hSubEq 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (hSubEq 4 _ _ _ (hInd2 h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (hSubEq 5 _ _ _ hm (hInd2 hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (hSubEq 6 _ _ _ (hInd2 hg (by norm_num)) hm').1
    exact hInd2 (hSubEq 7 _ _ _ hs (hInd2 hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (gridScale G g j) * G (gridScale G g j) + d ≤ G^[99] (gridScale G g j + d)
    have hs : gridScale G g j ≤ G^[0] (gridScale G g j + d) := Nat.le_add_right _ d
    have hGOne := (hSubEq 0 _ _ _ hs hs).2.2.2.2.2
    have hGSq := (hSubEq 1 _ _ _ hGOne hGOne).2.2.2.1
    have hp := (hSubEq 2 _ _ _ hGSq (hInd2 hGOne (by norm_num))).2.1
    have hd : d ≤ G^[3] (gridScale G g j + d) := hGrowthLe3 3 (Nat.le_add_left d _)
    exact hInd2 (hSubEq 3 _ _ _ hp hd).1 (by norm_num)

theorem growth_grid_scale_add_le_lift (additionLawsExistIff : GrowthClosureProperties) (hIndexJ : IteratedLift 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (gridScale G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, hSubEq, -⟩ := additionLawsExistIff G hIndexJ.1
  have hs : gridScale G g k + d ≤ G^[0] (gridScale G g g + d) := Nat.add_le_add_right (grid_scale_monotone hlt g hk) d
  exact ((hSubEq 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (iterate_grid_scale_add_le_lift additionLawsExistIff hIndexJ g d)

theorem grid_polynomial_count_le_lift (additionLawsExistIff : GrowthClosureProperties) (hIndexJ : IteratedLift 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ gridScale G g k) :
    G (gridScale G g k) * (2 ^ (G (gridScale G g k) + 1) + 1) ^ (G (gridScale G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, hSubEq, hGrowth, -⟩ := additionLawsExistIff G hIndexJ.1
  have hInd2 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : gridScale G g k ≤ gridScale G g g := grid_scale_monotone hlt g hk
  have he : G (gridScale G g k) ≤ G^[1] (gridScale G g g) := hIndexJ.1.1 hy
  have h1 : 1 ≤ G^[3] (gridScale G g g) := le_trans (by norm_num) (hGrowth _)
  have he1 := (hSubEq 3 _ _ _ (hInd2 he (by norm_num)) h1).1
  have h2 := (hSubEq 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (hSubEq 5 _ _ _ h2 (hInd2 h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (gridScale G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have hPowBound8 := (hSubEq 6 _ _ _ (hInd2 he1 (by norm_num)) hm').2.2.1
  have hpow2 := (hSubEq 7 _ _ _ (hInd2 h21 (by norm_num)) hPowBound8).2.2.1
  have imported_bound_spec := (hSubEq 8 _ _ _ (hInd2 he (by norm_num)) hpow2).2.1
  exact (imported_bound_spec.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (iterate_grid_scale_add_le_lift additionLawsExistIff hIndexJ g 0)

end Bounds

theorem exists_gridBoundary {G : ℕ → ℕ} (hnext : RegularSystemStep) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (hDataZ : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded2 (gridScale G g k) (H j)) ∧ IsRegularSystemAt U H z ∧
      ¬ Exceptional2 (G (gridScale G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, Bounded2 (gridScale G g k) (H j)) → IsRegularSystemAt U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded2 (gridScale G g k) (H j)) ∧
        IsRegularSystemAt U H z ∧ ¬ Exceptional2 (G (gridScale G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => bounded_mono17 (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : Exceptional2 (G (gridScale G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', hHReal, hEPrime⟩ := hnext _ Z K U H z (fun j => bounded_mono17 (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) hHReal hEPrime
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using hDataZ) (fun _ => ⟨by simp, by simp⟩) (regular_system_univ_zero z)

theorem exists_dense_point_height_bound (additionLawsExistIff : GrowthClosureProperties) (hnext : RegularSystemStep) (hgen : NonexceptionalTupleSelection) (hPowBound8 : RegularSystemProductConstruction)
    {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, Bounded2 g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (gridScale G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, Bounded2 n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), IsTangentData ρ' x v → Exceptional2 (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, tangentLogMinor x v (a w) ≠ 0) → (∀ w, tangentLogMinor x v (b w) ≠ 0) →
          placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, IsRegularPointWithTangentBasis ρ z p.1 p.2)
    (hD : HasDenseRange (G' g) T) :
    ∃ p ∈ T, CorrectedPlaceLogSumBound z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (additionLawsExistIff G hIndexJ.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have hDataZ : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, hNotExceptional4⟩ := exists_gridBoundary (G := G) hnext hlt z hDataZ
  have hnNonneg : g + 3 * (g + 1) * g ≤ gridScale G g k := grid_scale_monotone hlt g (Nat.zero_le k)
  have hgn : g ≤ gridScale G g k := le_trans (Nat.le_add_right _ _) hnNonneg
  have hzMem : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    coord_ne_zero_of_not_exceptional (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) hNotExceptional4 ⟨j, hj⟩
  have hPairedNondeg : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have hCardEstimate3 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, hpSpec4⟩ := hgen (G (gridScale G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T hNotExceptional4
    (has_dense_range_antitone2 hD (grid_polynomial_count_le_lift additionLawsExistIff hIndexJ hk (by omega)))
  obtain ⟨R, V, hR, hWittDegree, hInvSize⟩ := hPowBound8 (gridScale G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => bounded_mono17 (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have hCardFormula : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      gridScale G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at hCardEstimate3
    omega
  rcases hF (gridScale G g k) _ _ R hgn hCardFormula hR _ V hWittDegree with hex | hbound
  · exact absurd hex hpSpec4
  refine (exists_relative_bound_of_sum_le (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := sum_relative_det_le_chart_sum hzMem ?hX₁ ?hX₂ hInvSize a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => combined_log_det_ne_zero hzMem hInvSize fun i => ha i w)
    (fun w => combined_log_det_ne_zero hzMem hInvSize fun i => hb i w)
  have h3 : ∑ l, logHeight₁ (Sum.elim (Sum.elim (fun j : U => z j) fun q : Fin (3 * (g + 1)) × σ =>
      (p q.1).1 (.inl q.2)) (Sum.elim (fun j : {j // j ∉ U} => z j) fun q : Fin (3 * (g + 1)) × ν =>
        (p q.1).1 (.inr q.2)) l) = ∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hsplit : ∑ j : U, logHeight₁ (z j) + ∑ j : {j // j ∉ U}, logHeight₁ (z j) = ∑ j, logHeight₁ (z j) := by
      convert Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ U) fun j => logHeight₁ (z j)
    linarith
  rw [h3] at h2
  have hK' := hK k hk
  have hA : 0 ≤ ∑ j, logHeight₁ (z j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hB : 0 ≤ ∑ i, ∑ l, logHeight₁ ((p i).1 l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hng : (g : ℝ) + 1 ≤ gridScale G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have hqLower : 1 / ((gridScale G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have hTwoLe7 : 1 / ((gridScale G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (gridScale G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((gridScale G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right hqLower hB, mul_le_mul_of_nonneg_right hTwoLe7 hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end DenseHeightBoundReduction

open DenseHeightBoundReduction in
theorem derive_dense_height_bound : DenseHeightBoundReduction := by
  intro additionLawsExistIff hnext hgen hPowBound8 G G' hIndexJ
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine exists_dense_point_height_bound additionLawsExistIff hnext hgen hPowBound8 hIndexJ g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (gridScale G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast growth_grid_scale_add_le_lift additionLawsExistIff hIndexJ hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (gridScale G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine exists_dense_point_height_bound additionLawsExistIff hnext hgen hPowBound8 hIndexJ g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (gridScale G g k) : ℝ) ≤ G' g := by
      exact_mod_cast growth_grid_scale_add_le_lift additionLawsExistIff hIndexJ hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (gridScale G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end ArithmeticResults.RelativeHeightBounds
