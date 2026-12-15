/- Reading edition
Rewrites period coordinates using a chart with nonzero denominator and determinant
formulas for sums and products to construct bounded specialization data.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.L.LocalBoundsFromChartCover

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.importedCharts ArithmeticCore.V.importedCharts.AdmissibleBounds

namespace PeriodChartSpecializationBound

theorem bounded_mono118 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 g p) (hg : g ≤ g') :
    Bounded2 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono118 hb hg, he⟩

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  simp [support_one, Nat.one_le_two_pow]

theorem infinite_place_aeval_le_two_pow {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) {F : Type} [Field F]
    [NumberField F] (w : InfinitePlace F) (ξ : σ → F) (hξ : ∀ j, w (ξ j) ≤ 1) : w (aeval ξ p) ≤ (2 ^ g : ℕ) := by
  have hValLe7 : ∀ v, w (aeval ξ (monomial v (p.coeff v))) ≤ ((p.coeff v).natAbs : ℝ) := by
    intro v
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_cast]
    have h1 : w (v.prod fun n e => ξ n ^ e) ≤ 1 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg _ _) fun n _ => by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ n)
    calc |((p.coeff v : ℤ) : ℝ)| * w (v.prod fun n e => ξ n ^ e) ≤ |((p.coeff v : ℤ) : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ((p.coeff v).natAbs : ℝ) := by rw [mul_one, Nat.cast_natAbs, Int.cast_abs]
  calc w (aeval ξ p) = w (∑ v ∈ p.support, aeval ξ (monomial v (p.coeff v))) := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
    _ ≤ ∑ v ∈ p.support, w (aeval ξ (monomial v (p.coeff v))) := w.1.sum_le _ _
    _ ≤ ∑ v ∈ p.support, ((p.coeff v).natAbs : ℝ) := Finset.sum_le_sum fun v _ => hValLe7 v
    _ ≤ (2 ^ g : ℕ) := by rw [← Nat.cast_sum]; exact_mod_cast hp.2

abbrev independentParameterField3 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : IndependentParameterField :=
  { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h }

theorem chart_eval_zero_eq_aeval (P : Pair) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : chartEval2 P 0 p = aeval P.x p := by
  simp only [chartEval2, P.x_zero, div_one]

theorem exists_chart_zero_aeval_ne_zero {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : importedCharts.PeriodRepresentation P m k f) :
    ∃ t, C.chart2 t = 0 ∧ aeval P.x (C.s t) ≠ 0 := by
  by_contra h
  push Not at h
  have hp := C.partition 0
  rw [Finset.sum_eq_zero] at hp
  · exact (Nat.cast_ne_zero.2 C.den_pos.ne') hp.symm
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [chart_eval_zero_eq_aeval, map_mul, h t ht.2, mul_zero]

theorem period_eq_sum_of_chart_zero {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (C : importedCharts.PeriodRepresentation P m k f) {t : Fin C.hPair6}
    (ht : C.chart2 t = 0) (hs : aeval P.x (C.s t) ≠ 0) (i : Fin N) :
    f i = (aeval P.x (C.s t))⁻¹ * ∑ a, aeval P.x (C.c t i a) * ∏ l, P.logJacobian2 (C.u t a l) := by
  have he := C.expand t i
  simp only [ht, chart_eval_zero_eq_aeval, P.x_zero, one_pow, div_one] at he
  rw [← he, inv_mul_cancel_left₀ hs]

theorem sum_eq_rank_one_det_sub_one {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) :
    ∑ a, v a = (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K)).det + -1 := by
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem one_add_replicate_col_mul_row_apply {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (v : ι → K) (a b : ι) :
    (1 + Matrix.replicateCol Unit v * Matrix.replicateRow Unit fun _ => (1 : K) : Matrix ι ι K) a b =
      ((if a = b then 1 else 0 : ℤ) : K) + v a := by
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
  split_ifs <;> simp

theorem mul_prod_eq_diagonal_det {μ K : Type} [Fintype μ] [DecidableEq μ] [Field K] (c : K) (J : μ → K) :
    c * ∏ l, J l = (Matrix.diagonal fun o : Option μ => o.elim c J).det := by
  rw [Matrix.det_diagonal, Fintype.prod_option]
  rfl


theorem sum_of_chart_sizes_le_pow_six {M N p t m n g B : ℕ} (hM : M ≤ g) (hN : N ≤ g) (hp : p ≤ g) (ht : t ≤ g) (hm : m ≤ g)
    (hn : n ≤ g + 1) (hB : g + 2 ≤ B) (hBSq : 4 ≤ B) :
    M + 1 + (M + 1) + (N + 2 + (p * (t * m) + p * (t * m) + (p * (t * (m * n)) + p * (t * (m * n))))) ≤
      B ^ 6 := by
  have h1 : p * (t * m) ≤ B * B * B := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 : p * (t * (m * n)) ≤ B * B * B * B := by
    rw [show p * (t * (m * n)) = p * (t * m) * n by ring]; exact Nat.mul_le_mul h1 (by omega)
  have h3 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : B ≤ B * B * B * B := by nlinarith
  have h5 : 8 * (B * B * B * B) ≤ B ^ 6 := by
    have : 8 ≤ B * B := by nlinarith
    calc 8 * (B * B * B * B) ≤ B * B * (B * B * B * B) := Nat.mul_le_mul_right _ this
      _ = B ^ 6 := by ring
  omega

theorem add_mul_two_pow_product_le_pow_six {x d p t g B : ℕ} (hx : x ≤ B * B * B) (hd : d ≤ B) (hp : p ≤ B) (ht : t ≤ B) (hg : 2 ^ g ≤ B)
    (hBSq : 4 ≤ B) : x + d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B ^ 6 := by
  have h1 : p * t * 2 ^ g * 2 ^ g ≤ B * B * B * B :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp ht) hg) hg
  have h2 : d * (p * t * 2 ^ g * 2 ^ g + 1) ≤ B * (B * B * B * B + 1) := Nat.mul_le_mul hd (by omega)
  have e : B ^ 6 = B * (B * B * B * B * B) := by ring
  have h3 : B * B * B ≤ B * B * B * B * B :=
    calc B * B * B = B * B * B * 1 := (mul_one _).symm
      _ ≤ B * B * B * (B * B) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = B * B * B * B * B := by ring
  have h4 : B ≤ B * B * B * B * B := by nlinarith
  have h5 : 4 * (B * B * B * B * B) ≤ B * (B * B * B * B * B) := Nat.mul_le_mul_right _ hBSq
  have h6 : B * (B * B * B * B + 1) = B * B * B * B * B + B := by ring
  rw [e]
  omega

theorem pow_six_le_growth {G : ℕ → ℕ} (hG : Good G) {B : ℕ} (hBSq : 4 ≤ B) : B ^ 6 ≤ G B :=
  calc B ^ 6 ≤ B ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ G B := hG.2 B

end PeriodChartSpecializationBound

open PeriodChartSpecializationBound in
theorem period_cover_of_box_estimates : PeriodChartBoundOfBoxEstimates := by
  classical
  intro G G' hL hS g P T m k N f C hf hP hD hC
  obtain ⟨hMAux8, hResult2, -, -, -, -, -, hDerivationAux, -⟩ := hS
  obtain ⟨hGrowth9, hGG'⟩ := hL
  have hle : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hGrowth9.2 b)
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij =>
    Monotone.monotone_iterate_of_le_map hGrowth9.1 (hle g) hij
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hB : (g + 2) ^ (g + 2) ≤ G g := hGrowth9.2 g
  have hTwoLe : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hB
  have hBSq : 4 ≤ G g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hBg : 2 ^ g ≤ G g :=
    ((Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) g).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans hB
  have hg2 : ∀ {i}, 1 ≤ i → g + 2 ≤ G^[i] g := fun hi => hTwoLe.trans (hmono hi)
  have htop : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99)).trans (hGG' g)
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := independentParameterField3 P T hind
  have hx : ∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → i ≤ j → AlgOfSize2 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => alg_of_size_mono2 h (hmono hij)
  have hx0 : ∀ i, AlgOfSize2 (G^[i] g) (P.x ∘ T) (P.x 0) := fun i => up (i := 0) (hx 0) (Nat.zero_le i)
  have add : ∀ {i} {a b : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → AlgOfSize2 (G^[i] g) (P.x ∘ T) b →
      AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (a + b) := fun ha hb => by rw [← hs]; exact (hMAux8 E _ _ _ ha hb).1
  have mul : ∀ {i} {a b : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → AlgOfSize2 (G^[i] g) (P.x ∘ T) b →
      AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by rw [← hs]; exact (hMAux8 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (hMAux8 E _ _ _ ha ha).2.2.2.1
  have constantLift : ∀ i (c : ℤ), c.natAbs ≤ 1 → AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (c : P.K) := fun i c hc => by
    rw [← hs]; exact (hMAux8 E _ _ _ (hx0 i) (hx0 i)).2.2.2.2.2 c (hc.trans Nat.one_le_two_pow)
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K), Fintype.card ι ≤ G^[i] g →
      (∀ a b, AlgOfSize2 (G^[i] g) (P.x ∘ T) (A a b)) → AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (hResult2 E _ _).2 A hc hA
  have poly : ∀ p : MvPolynomial (Fin (P.M + 1)) ℤ, Bounded2 g p → AlgOfSize2 (G^[1] g) (P.x ∘ T) (aeval P.x p) :=
    fun p hp => by
      rw [Function.iterate_one]
      exact (hResult2 E g _).1 P.x _ hx ⟨p, 1, hp, bounded_one g, by simp, by simp⟩
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    omega
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  have hC4 := hC.1
  have hu : ∀ t a l i, AlgOfSize2 (G^[1] g) (P.x ∘ T) (C.u t a l i) := fun t a l i => by
    rw [Function.iterate_one]; exact (hResult2 E g _).1 P.x _ hx (hC.2.2.2 t a l i)
  have hdy : ∀ j i, AlgOfSize2 (G^[1] g) (P.x ∘ T) (P.shiftDerivation j (P.x (T i))) := fun j i => by
    rw [hD i j]
    split_ifs
    · simpa using constantLift 0 1 (by norm_num)
    · simpa using constantLift 0 0 (by norm_num)
  have hDerivative : ∀ j {a : P.K}, AlgOfSize2 (G^[1] g) (P.x ∘ T) a → AlgOfSize2 (G^[2] g) (P.x ∘ T) (P.shiftDerivation j a) := fun j a ha => by
    rw [← hs]
    have h1 := hg2 (i := 1) le_rfl
    exact hDerivationAux E _ (P.shiftDerivation j) a ⟨(Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g),
      (Fintype.card_fin P.n).le.trans (by omega : P.n ≤ G^[1] g), hdy j⟩ ha
  have hIndexJ : ∀ t a l, AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 (C.u t a l)) := fun t a l => by
    unfold Pair.logJacobian2
    have h1 := hg2 (i := 3) (by norm_num)
    refine det _ (by rw [Fintype.card_fin]; omega) fun i j => ?_
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul (hDerivative j (hu t a l i)) (inv (hu t a l i))
  obtain ⟨t₀, ht₀, hs₀⟩ := exists_chart_zero_aeval_ne_zero C
  have hValLe7 : ∀ i a, AlgOfSize2 (G^[5] g) (P.x ∘ T) (aeval P.x (C.c t₀ i a) * ∏ l, P.logJacobian2 (C.u t₀ a l)) :=
    fun i a => by
      rw [mul_prod_eq_diagonal_det]
      have h1 := hg2 (i := 4) (by norm_num)
      refine det _ (by rw [Fintype.card_option, Fintype.card_fin]; omega) fun o o' => ?_
      rw [Matrix.diagonal_apply]
      split_ifs
      · rcases o with _ | l
        · exact up (poly _ (hC.2.2.1 t₀ i a)) (by norm_num)
        · exact hIndexJ t₀ a l
      · simpa using constantLift 3 0 (by norm_num)
  have hsum : ∀ i, AlgOfSize2 (G^[8] g) (P.x ∘ T)
      (∑ a, aeval P.x (C.c t₀ i a) * ∏ l, P.logJacobian2 (C.u t₀ a l)) := fun i => by
    rw [sum_eq_rank_one_det_sub_one]
    have h1 := hg2 (i := 6) (by norm_num)
    refine add (det _ (by rw [Fintype.card_fin]; omega) fun a b => ?_) (by simpa using constantLift 6 (-1) (by norm_num))
    rw [one_add_replicate_col_mul_row_apply]
    exact add (constantLift 4 _ (by split_ifs <;> norm_num)) (hValLe7 i a)
  have hFrameEstimate : ∀ i, AlgOfSize2 (G^[9] g) (P.x ∘ T) (f i) := fun i => by
    rw [period_eq_sum_of_chart_zero C ht₀ hs₀ i]
    exact mul (up (inv (poly _ (hC.2.1 t₀).1)) (by norm_num)) (hsum i)
  obtain ⟨j₀, hjZero⟩ := P.proper
  let e := (Fintype.equivFin
    {q : Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m // P.logJacobian2 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m) ⊕ (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m)) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n) ⊕ (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.logJacobian2 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.logJacobian2 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  have hgen : ∀ q, AlgOfSize2 (G^[10] g) (P.x ∘ T) (gen q) := by
    rintro ((b | b) | (i | c) | (q | q) | (q | q))
    · exact up (i := 0) (hx b) (by norm_num)
    · exact up (inv (i := 0) (hx b)) (by norm_num)
    · exact up (hFrameEstimate i) (by norm_num)
    · cases c
      · exact up (inv (poly _ (hP.2.2.2 j₀))) (by norm_num)
      · exact inv (hFrameEstimate i₀)
    · exact up (hIndexJ _ _ _) (by norm_num)
    · exact up (inv (hIndexJ _ _ _)) (by norm_num)
    · exact up (hu _ _ _ _) (by norm_num)
    · exact up (inv (hu _ _ _ _)) (by norm_num)
  refine ⟨_, C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, ?_, ⟨?_, ?_⟩, fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  · refine le_trans ?_ ((pow_six_le_growth hGrowth9 hBSq).trans htop)
    refine add_mul_two_pow_product_le_pow_six ?_ (by omega : C.den ≤ G g) (by omega : C.hPair6 ≤ G g) (by omega : C.pairing_radical_bound ≤ G g) hBg hBSq
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega : C.hPair6 ≤ G g) (by omega : C.pairing_radical_bound ≤ G g))
      (by omega : m ≤ G g)
  · refine (Finset.card_image_le.trans ?_).trans ((pow_six_le_growth hGrowth9 hBSq).trans htop)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hM := hP.1
    exact sum_of_chart_sizes_le_pow_six (by omega : P.M ≤ g) (by omega : N ≤ g) (by omega : C.hPair6 ≤ g) (by omega : C.pairing_radical_bound ≤ g)
      (by omega : m ≤ g) hn hTwoLe hBSq
  · rintro _ hq
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hq
    exact alg_of_size_mono2 (hgen q) ((hmono (by norm_num : 10 ≤ 99)).trans (hGG' g))
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have hIndexJ : ∀ t a l, P.logJacobian2 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.logJacobian2 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (val_inv_and_ne_zero3 z (hf i₀) hfi hi₀).2
  choose chosenPoint2 finiteUnit hFiniteBound5 hbF huF using fun w : FinitePlace F =>
    exists_finite_place_chart_bounds P C z hx hxi hf hIndexJ hu hui hy (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1))
      (Dvd.intro _ rfl) w
  choose infiniteChart aI hInfiniteBound4 hB7 using fun w : InfinitePlace F =>
    exists_infinite_place_chart_bounds P C z hx hxi hf hIndexJ hy (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1)) w
      (fun t ξ hξ => infinite_place_aeval_le_two_pow (hC.2.1 t).2 w ξ hξ)
      (fun t i a ξ hξ => infinite_place_aeval_le_two_pow (hC.2.2.1 t i a) w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inv_and_ne_zero3 z (hIndexJ _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (val_inv_and_ne_zero3 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(infiniteChart w, aI w, l), hInfiniteBound4 w l⟩, fun l w => e.symm ⟨(chosenPoint2 w, finiteUnit w, l), hFiniteBound5 w l⟩, ?_, ?_, ?_⟩
  · rw [← (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).2]
    exact (val_inv_and_ne_zero3 z (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).1 hgi hjZero).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hB7 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
