/- Reading edition
Establishes size bounds for polynomial quotients under inversion and substitution and
applies them to coordinates arising from bounded period representations.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatementsPart2
public import P.Vojta.C.ChartBoundsAtNumberFieldPlaces
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open StatementData NumberField MvPolynomial ArithmeticCore.V.importedCharts ArithmeticCore.V.importedCharts.AdmissibleBounds ArithmeticCore.V.Vojta
  ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_add_le coeff_l1_norm_neg coeff_l1_norm_monomial coeff_l1_norm_sum_le coeff_l1_norm_prod_le
  coeff_l1_norm_mul_le coeff_l1_norm_pow_le coeff_l1_norm_one exponent_le_sum)

section SelectionBounds

private theorem bounded_mono26 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p)
    (hgh : g ≤ h) : Bounded2 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem bounded_zero {σ : Type} (h : ℕ) : Bounded2 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_one {σ : Type} (h : ℕ) : Bounded2 h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [coeff_l1_norm_one]
  exact Nat.one_le_two_pow

private theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, coeff_l1_norm_monomial, Int.natAbs_one]
  norm_num

private theorem coeff_l1_norm_rename_le {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename e p) ≤ coeffNatAbsSum5 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, coeff_l1_norm_monomial]

private theorem bounded_rename11 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 g p) : Bounded2 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (coeff_l1_norm_rename_le e p).trans hp.2⟩

private theorem infinite_place_aeval_le_coeff_l1_norm {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ coeffNatAbsSum5 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [coeffNatAbsSum5, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_cast,
    Nat.cast_natAbs, Int.cast_abs]
  have hProductSqBound : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left hProductSqBound (abs_nonneg _)).trans (mul_one _).le

end SelectionBounds

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem quot_of_size_mono {x : K} {g h : ℕ} (hx : QuotOfSize2 g y x) (hgh : g ≤ h) :
    QuotOfSize2 h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, bounded_mono26 ha hgh, bounded_mono26 hb hgh, h0, he⟩

private theorem quot_of_size_aeval {h : ℕ} {p : MvPolynomial τ ℤ} (hp : Bounded2 h p) :
    QuotOfSize2 h y (aeval y p) :=
  ⟨p, 1, hp, bounded_one h, by simp, by simp⟩

private theorem quot_of_size_inv {h : ℕ} {x : K} (hx : QuotOfSize2 h y x) : QuotOfSize2 h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, hNonneg6, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, bounded_zero h, bounded_one h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero hNonneg6 h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem exists_bounded_clear_denominators {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, Bounded2 h' (a l)) (hb : ∀ l, Bounded2 h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : Bounded2 h p) : ∃ q : MvPolynomial τ ℤ, Bounded2 (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (exponent_le_sum s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, Bounded2 (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s hsMem11 l
    have hDegreeSplit2 : s l + (h - s l) = h := by have := hs s hsMem11 l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, hDegreeSplit2]
    · change coeffNatAbsSum5 _ ≤ _
      refine (coeff_l1_norm_mul_le _ _).trans ?_
      calc coeffNatAbsSum5 (a l ^ s l) * coeffNatAbsSum5 (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, hDegreeSplit2, mul_comm]
  have hProductSqBound : ∀ s ∈ p.support,
      Bounded2 (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s hsMem11
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s hsMem11 l).1).trans ?_
      simp
    · change coeffNatAbsSum5 _ ≤ _
      refine (coeff_l1_norm_prod_le _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s hsMem11 l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hsMem11 => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hProductSqBound s hsMem11).1.trans (by rw [mul_assoc]; omega)
  · change coeffNatAbsSum5 _ ≤ _
    refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ s ∈ p.support, coeffNatAbsSum5 (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s hsMem11 => (coeff_l1_norm_mul_le _ _).trans ?_
          rw [C_apply, coeff_l1_norm_monomial]
          exact Nat.mul_le_mul_left _ (hProductSqBound s hsMem11).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have hAevalSum : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [hAevalSum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s hsMem11 => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have hDegreeSplit2 : s l + (h - s l) = h := by have := hs s hsMem11 l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, hDegreeSplit2]]
    ring

private theorem quot_of_size_trans {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, QuotOfSize2 h' y (w l)) {x : K} (hx : QuotOfSize2 h w x) :
    QuotOfSize2 (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb hNonneg6 hab using hw
  obtain ⟨p, q, hp, hq, hDenom, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := exists_bounded_clear_denominators a b ha hb hab p hp
  obtain ⟨q', hq', hDenomEq⟩ := exists_bounded_clear_denominators a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (hNonneg6 l)
  refine ⟨p', q', hp', hq', by rw [hDenomEq]; exact mul_ne_zero hDenom hB, ?_⟩
  rw [hDenomEq, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem quot_of_size_coordinate (b : Fin (P.M + 1)) : QuotOfSize2 1 P.x (P.x b) :=
  ⟨X b, 1, bounded_X b, bounded_one 1, by simp, by simp⟩

private theorem quot_of_size_coordinate_ratio (j b : Fin (P.M + 1)) :
    QuotOfSize2 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, bounded_X j, bounded_X b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section OrderedLevels
variable {G : ℕ → ℕ}

private theorem pow_hundred_le_base_growth (a b : ℕ) : (b + 2) ^ 100 ≤ baseGrowth a b := by
  unfold baseGrowth
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem quadratic_le_of_pow_hundred_le (hEventually17 : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (hEventually17 b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end OrderedLevels

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem quot_of_size_period_coordinate (hEventually17 : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : PairBounded2 g P T) {m k N : ℕ} {f : Fin N → P.K} (C : importedCharts.PeriodRepresentation P m k f)
    (hC : PeriodRepresentationSized g C) (hIndexJ : ∀ t a l, QuotOfSize2 (G g) P.x (P.logJacobian2 (C.u t a l)))
    (i : Fin N) : QuotOfSize2 (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.chart2 t = 0),
      chartEval2 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : chartEval2 P (C.chart2 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold chartEval2 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := quadratic_le_of_pow_hundred_le hEventually17 g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have hFourGLe : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.chart2 t)) fun j => P.x j / P.x (C.chart2 t))
      fun q => P.logJacobian2 (C.u t q.1 q.2)
  have hW : ∀ l, QuotOfSize2 (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact quot_of_size_mono (quot_of_size_coordinate P (C.chart2 t)) h1
    · change QuotOfSize2 _ _ (P.x j / P.x (C.chart2 t))
      exact quot_of_size_mono (quot_of_size_coordinate_ratio P j (C.chart2 t)) h1
    · exact hIndexJ t a l
  have hX : ∀ q,
      coeffNatAbsSum5 (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, coeff_l1_norm_monomial, Int.natAbs_one]
  have hPolyEq : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have hPolyProp : coeffNatAbsSum5 (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m)) ℤ))
        ≤ C.pairing_radical_bound * 2 ^ g := by
    refine (coeff_l1_norm_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((coeff_l1_norm_pow_le _ _).trans (by rw [hX, one_pow]))
      ((coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (coeff_l1_norm_mul_le _ _).trans ?_
    refine (Nat.mul_le_mul ((coeff_l1_norm_rename_le _ _).trans (hC.2.2.1 t i a).2)
      ((coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have hCardLePow : C.pairing_radical_bound ≤ 2 ^ g :=
    (show C.pairing_radical_bound ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : QuotOfSize2 (G g) W (f i) := by
    refine ⟨_, _,
      bounded_mono26 (⟨hPolyEq.trans (by have := hC.1; omega), hPolyProp.trans ?_⟩ : Bounded2 (4 * g) _) hFourGLe,
      bounded_mono26 (bounded_rename11 (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.pairing_radical_bound * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ hCardLePow
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold chartEval2 at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.chart2 t)) (C.s t) * f i =
        P.x (C.chart2 t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.chart2 t)) (C.c t i a) *
          ∏ l, P.logJacobian2 (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.chart2 t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.pairing_radical_bound * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine quot_of_size_mono (quot_of_size_trans hW hquot) ?_
  have hh := hEventually17 (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem period_reduction_of_quotient_bounds : periodJacobianForwardReduction := by
  classical
  intro a₀ G G' hEnergy hGrowthCond g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, hGrowth⟩, hG'⟩ := hEnergy
  have hEventually17 : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (pow_hundred_le_base_growth a₀ b).trans (hGrowth b)
  have hIdLe : id ≤ G := fun b => by
    have := quadratic_le_of_pow_hundred_le hEventually17 b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have hComp : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le hIdLe hi g).trans (hG' g)
  have hsq := quadratic_le_of_pow_hundred_le hEventually17 g
  have hgg := Nat.le_mul_self g
  have hGGLe : G (G g) ≤ G' g := hComp (i := 2) (by norm_num)
  have hGOne : G g ≤ G' g := hComp (i := 1) (by norm_num)
  have hgLe : g ≤ G' g := le_trans (by linarith) hGOne
  have hOneLe : 1 ≤ G' g := le_trans (by linarith) hGOne
  have hIndexJ : ∀ t a l, QuotOfSize2 (G g) P.x (P.logJacobian2 (C.u t a l)) :=
    fun t a l => ((hGrowthCond g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have hQuotSize : ∀ i, QuotOfSize2 (G (G g)) P.x (f i) := quot_of_size_period_coordinate hEventually17 hP C hC hIndexJ
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, hProper⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m // P.logJacobian2 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => quot_of_size_mono (hQuotSize i) hGGLe,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.hPair6 * (C.pairing_radical_bound * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) hGOne
    calc C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, QuotOfSize2 s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (quot_of_size_mono hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (quot_of_size_coordinate P b) hOneLe
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (quot_of_size_inv (quot_of_size_coordinate P b)) hOneLe
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (hQuotSize i) hGGLe
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (quot_of_size_inv (hQuotSize i₀)) hGGLe
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (quot_of_size_inv (quot_of_size_aeval (hP.2.2.2 j₀))) hgLe
    have hMemA : ∀ t a l, P.logJacobian2 (C.u t a l) ∈ z.A := fun t a l => hmem (hIndexJ t a l) hGOne
    have hJi : ∀ t a l, (P.logJacobian2 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (quot_of_size_inv (hIndexJ t a l)) hGOne
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) hgLe
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (quot_of_size_inv (hC.2.2.2 t a l i)) hgLe
    have hy : z.val (f i₀) ≠ 0 := (val_inv_and_ne_zero3 z (hf i₀) hfi hi₀).2
    choose finBase finCoeff finBound hbF huF using fun w : FinitePlace F =>
      exists_finite_place_chart_bounds P C z hx hxi hf hMemA hum hui hy
        (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose infBase aI infBound hB7 using fun w : InfinitePlace F =>
      exists_infinite_place_chart_bounds P C z hx hxi hf hMemA hy
        (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (paddedTensor := 2 ^ g) w
        (fun t ξ hξ => (infinite_place_aeval_le_coeff_l1_norm w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (infinite_place_aeval_le_coeff_l1_norm w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inv_and_ne_zero3 z (hMemA _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (val_inv_and_ne_zero3 z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(infBase w, aI w, l), infBound w l⟩, fun l w => e.symm ⟨(finBase w, finCoeff w, l), finBound w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).2]
      exact (val_inv_and_ne_zero3 z (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).1 hgi hProper).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hB7 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end ArithmeticCore.V.FourPointHypotheses
