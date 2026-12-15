/- Reading edition
Bounds absolute values of specialized roots of monic polynomials using coefficient sizes,
variable bounds, and support counts, with a sharper nonarchimedean estimate.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Vojta.A.AbsoluteValueBoundsForIntegralElements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Finset MvPolynomial ArithmeticCore.V.Vojta

namespace SpecializedRootBound

section Bounds
variable {G G' : ℕ → ℕ}

theorem lt_growth (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem iterate_le_iterate_of_le5 (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_growth hG _).le

theorem add_le_iterate (hG : Good G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_growth hG (G^[n] b)
    omega

theorem iterate_le_lift_of_le_99 (hIndexJ : IteratedLift 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_le_iterate_of_le5 hIndexJ.1 g (by have := add_le_iterate hIndexJ.1 g 99; omega)
  have h3 : jump2 G g ≤ G' g := by simpa using hIndexJ.2 g
  exact h2.trans h3

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hIndexWeightEq, hsum⟩, hRealization⟩ := h
  exact ⟨H, hH, ⟨hIndexWeightEq.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, hRealization⟩

theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : QuotOfSize2 g w x) (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem support_factor_le_second_growth (hG : Good G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (lt_growth hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem card_support_le_of_total_degree_le2 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ hDegreeLe => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun hDegreeLe)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def lowerScalarCoeffs (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem mem_lower_scalar_coeffs {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ lowerScalarCoeffs W := by
  classical
  unfold lowerScalarCoeffs
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem exists_coeff_of_mem_lower_scalar_coeffs {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ lowerScalarCoeffs W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold lowerScalarCoeffs at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem abs_val_root_le_of_monic {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : ArithmeticCore.V.RationalPoint2 K F)
    (hSA : ∀ a ∈ lowerScalarCoeffs W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (hRhoMem16 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (hCoeffLe22 : ∀ a ∈ lowerScalarCoeffs W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have hVal2 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [ArithmeticCore.V.RationalPoint2.val, hx]
  have hMemA : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (mem_lower_scalar_coeffs hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have hProdBound : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← hVal2]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have hPointwise : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, hMemA k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← hVal2]
    exact mul_le_mul (hCoeffLe22 _ (mem_lower_scalar_coeffs hk hd)) (hProdBound k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, hMemA k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => hPointwise k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have hMinPolyEval : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have hRelationZero : (⟨ρ, hRhoMem16⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, hRhoMem16⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← hMinPolyEval]
    simp only [hb]
  have hRootEq : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [hVal2 ρ hRhoMem16]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ hRelationZero
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(ArithmeticCore.V.LogJacobianBounds.abs_root_le_max_one_sum_coeff w n _ _ hRootEq).trans (max_le ?_ ?_), fun hw =>
    ArithmeticCore.V.LogJacobianBounds.nonarchimedean_monic_root_le w hw n _ _ hB (fun k hk => ?_) hRootEq⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact ArithmeticCore.V.LogJacobianBounds.nonarchimedean_sum_le2 hw _ _ (by linarith)
      (hPointwise k (mem_range.mp hk))

end Relation

end SpecializedRootBound

open SpecializedRootBound in
theorem specialized_root_bound_holds : SpecializedRootBound := by
  classical
  intro G G' hIndexJ hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := hIndexJ.1
  have hGrowthAux3 : Size2.BoxEstimates G := hT.1
  have hg1 : G g ≤ G' g := by simpa using iterate_le_lift_of_le_99 hIndexJ g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (lt_growth hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using iterate_le_lift_of_le_99 hIndexJ g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have hClosed4 : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) hClosed4
  obtain ⟨W, hW, hIndexWeightEq, hcoeff, hWAux8⟩ := hGrowthAux3.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have hgLe : g ≤ G g := (lt_growth hG g).le
  have hMonoEq : E.StructuralData (G g) c := ⟨hc.1.trans hgLe, hc.2.1.trans hgLe, fun l => alg_of_size_mono2 (hc.2.2 l) hgLe⟩
  have hAlgMem : ∀ x, AlgOfSize2 (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ lowerScalarCoeffs W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := exists_coeff_of_mem_lower_scalar_coeffs ha
    exact hAlgMem _ (alg_of_size_mono2 ((hcoeff k).2 d) hg1)
  have hCoeffLe22 : ∀ a ∈ lowerScalarCoeffs W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := exists_coeff_of_mem_lower_scalar_coeffs ha
    exact hwc _ (quot_of_size_mono (hGrowthAux3.2.2.2.2.1 E (G g) γ c _ hMonoEq ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (hAlgMem _ (alg_of_size_mono2 ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => hAlgMem _ (alg_of_size_mono2 (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := hAlgMem _ (alg_of_size_mono2 hf hg0)
  obtain ⟨h1, h2⟩ := abs_val_root_le_of_monic hW hWAux8 z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) hCoeffLe22 hwy
  have hSumBound4 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((support_factor_le_second_growth hG hIndexWeightEq le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => card_support_le_of_total_degree_le2 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have hPowBound8 : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have hSignBound : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg hSignBound (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 hSumBound4) (mul_le_mul_of_nonneg_left hPowBound8 hSignBound) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left hPowBound8 hSignBound)⟩

end ArithmeticResults.LogCotangent2
