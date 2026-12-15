/- Reading edition
Combines box estimates and height transfer hypotheses to construct bounded logarithmic
Jacobian charts for admissible pairs with Gaussian rank witnesses.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Arithmetic.S.SizeBoundsForSectionsAndQuotients
public import P.Arithmetic.G.GaussianChartCoefficientBound
public import P.Arithmetic.F.FinitePlaceChartBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria
  GaussianChartsFromTransfer

private theorem bounded_mono153 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 g p)
    (hg : g ≤ g') : Bounded2 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono153 hb hg, he⟩

private theorem val_eq_phi_of_mem20 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_aeval_of_mem3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let xiSub : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xiSub p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xiSub p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xiSub p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xiSub) = fun i => z.val (ξ i) := funext fun i => (val_eq_phi_of_mem20 z (hξ i)).symm
  rw [val_eq_phi_of_mem20 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem coordinate_ne_zero_of_log_jacobian_ne_zero2 {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.logJacobian2 (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.logJacobian2
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem iSup_eq_of_is_max {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem bounded_charts_of_height_transfer : GaussianChartsFromTransfer := by
  classical
  intro G G' hL hS hC hWeightEq3 g P T m k N f hf hD hPartitionAux hFApplied
  obtain ⟨t, ht, u, hu, hF⟩ := hFApplied
  have hG := hL.1
  have hP := hPartitionAux.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have hAtomCount2 : Sized2 P T (G^[8] g) m k u f := sized_of_forms_bounded hG hS hD hPartitionAux ht hu
  obtain ⟨j₀, hjZero⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.logJacobian2 (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.logJacobian2 (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, hGLePow, hgGrowth, hg1LeG, -⟩ := lift_bounds_factorial_iterate hL hn ht hcard
  have hτ : Fintype.card (coordinateParameterField P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := hAtomCount2.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, hNcard2⟩ := hC (coordinateParameterField P T hind) (G (G^[8] g)) hτ
  change {c : P.K | AlgOfSize2 (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | AlgOfSize2 (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at hNcard2
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (alg_of_size_mono2 (hAtomCount2.sec i).1 hg1LeG), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hNcard2.trans hGLePow
  · intro c hc
    exact alg_of_size_mono2 (hfin.mem_toFinset.1 hc) hgGrowth
  intro F _ _ z h𝒢
  have hz : ContainsAlgebraicElementsOfSize (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => mem_of_alg_of_size z hG hz (hAtomCount2.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have hNz2 := (val_inv_of_bounded z hG hz (hAtomCount2.sec i₀).1 (hAtomCount2.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.logJacobian2 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, hBounded3⟩ := exists_max_coord_jacobian_bound hG hWeightEq3 hind hF hAtomCount2 z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', hNPrimeNeZero2, -, hN'⟩ := hBounded3 i
    exact infinite_place_clear_denominator w hS hNPrimeNeZero2
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.logJacobian2 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ importedCharts.IsBadFinitePlace P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ importedCharts.IsBadFinitePlace P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, hBounded3⟩ := finite_place_chart_bound hG hWeightEq3 hind hF hAtomCount2 z hz w
        (fun N' h0 h1 => natCast_eq_one_of_factorial w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact hBounded3 i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, hBounded3⟩ := exists_max_coord_jacobian_bound hG hWeightEq3 hind hF hAtomCount2 z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', hNPrimeNeZero2, hOneLeN4, hN'⟩ := hBounded3 i
      exact finite_place_factorial_mul_le w hNPrimeNeZero2 hOneLeN4 (w.1.nonneg _) hN'
  choose selectRows II hJI hB7 hI using hinf
  choose badSet hShift8 hGen4 hbF hF2 hUAux4 using hfp
  refine ⟨fun h => hNz2 (by simpa using congrFun h i₀),
    fun a => (val_inv_of_bounded z hG hz (hAtomCount2.jac (e a).1 (e a).1).1 (hAtomCount2.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (val_inv_of_bounded z hG hz (hAtomCount2.unit _).1 (hAtomCount2.unit _).2
      (coordinate_ne_zero_of_log_jacobian_ne_zero2 (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨hShift8 w, hGen4 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have hEvalEq6 := hAtomCount2.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at hEvalEq6
    rw [← val_aeval_of_mem3 z P.x hxA (P.g j₀)]
    exact (val_inv_of_bounded z hG hz hEvalEq6.1 hEvalEq6.2 hjZero).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (selectRows w))) := iSup_eq_of_is_max _ _ (hB7 w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (badSet w))) := iSup_eq_of_is_max _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact hF2 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact hUAux4 w hR hM i

end ArithmeticCore.EffectiveHeights
