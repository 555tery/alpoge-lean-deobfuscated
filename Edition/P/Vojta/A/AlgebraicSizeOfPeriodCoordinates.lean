/- Reading edition
Uses box estimates over algebraically independent parameters to control inverses,
products, and quotients, then bounds the algebraic size of logarithmic Jacobians and
period coordinates.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.C.ChartBoundsAtNumberFieldPlaces
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField MvPolynomial ArithmeticCore.V.importedCharts ArithmeticCore.V.importedCharts.AdmissibleBounds ArithmeticCore.V.Vojta.Field
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5 coeff_l1_norm_add_le coeff_l1_norm_neg coeff_l1_norm_monomial coeff_l1_norm_sum_le coeff_l1_norm_prod_le
  coeff_l1_norm_mul_le coeff_l1_norm_pow_le coeff_l1_norm_one)

section OrderedLevels
variable {G : ℕ → ℕ}

private theorem linear_and_two_pow_and_three_le_growth (hG : Good G) (b : ℕ) : 4 * b + 4 ≤ G b ∧ 2 ^ b ≤ G b ∧ 3 ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ b ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h4 : 4 * b + 4 ≤ G b := le_trans (by nlinarith) (h2.trans (hG.2 b))
  exact ⟨h4, h3.trans (hG.2 b), by omega⟩

private theorem id_le_growth (hG : Good G) : id ≤ G := fun b => by
  have := (linear_and_two_pow_and_three_le_growth hG b).1
  simp only [id]
  omega

private theorem iterate_le_iterate_of_le28 (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (id_le_growth hG) hij b

private theorem hundred_mul_pow_five_le_second_iterate (hG : Good G) {b : ℕ} (hb : 1 ≤ b) : 100 * G b ^ 5 ≤ G (G b) := by
  set a := G b
  have ha : 27 ≤ a := le_trans (by norm_num)
    ((Nat.pow_le_pow_left (show 3 ≤ b + 2 by omega) 3).trans
      ((Nat.pow_le_pow_right (by omega) (show 3 ≤ b + 2 by omega)).trans (hG.2 b)))
  have h7 : (a + 2) ^ 7 ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : a ^ 5 ≤ (a + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 100 ≤ (a + 2) ^ 2 := by nlinarith
  calc 100 * a ^ 5 ≤ (a + 2) ^ 2 * (a + 2) ^ 5 := Nat.mul_le_mul h2 h5
    _ = (a + 2) ^ 7 := by ring
    _ ≤ G a := h7.trans (hG.2 a)

end OrderedLevels

section SelectionBounds

private theorem bounded_mono111 {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p)
    (hgh : g ≤ h) : Bounded2 h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize2 g y x) (hgh : g ≤ h) : AlgOfSize2 h y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono111 hb hgh, he⟩

private theorem alg_of_size_one_of_eq_int_cast {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {x : K}
    {c : ℤ} (hc : c.natAbs ≤ 1) (hx : x = c) : AlgOfSize2 1 y x := by
  refine ⟨X none - C c, fun h => ?_, ⟨?_, ?_⟩, by simp [hx]⟩
  · have := congrArg totalDegree (sub_eq_zero.1 h)
    rw [totalDegree_X, totalDegree_C] at this
    exact one_ne_zero this
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_X _).le
    · rw [totalDegree_C]; exact Nat.zero_le _
  · change coeffNatAbsSum5 (X none - C c) ≤ 2 ^ 1
    rw [sub_eq_add_neg]
    refine (coeff_l1_norm_add_le _ _).trans ?_
    rw [coeff_l1_norm_neg, X, C_apply, coeff_l1_norm_monomial, coeff_l1_norm_monomial]
    simp only [Int.natAbs_one]
    omega

private theorem coeff_norm_rename_le5 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename e p) ≤ coeffNatAbsSum5 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, coeff_l1_norm_monomial]

private theorem bounded_rename21 {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 g p) : Bounded2 g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (coeff_norm_rename_le5 e p).trans hp.2⟩

private theorem infinite_place_aeval_le_coeff_norm {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ coeffNatAbsSum5 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [coeffNatAbsSum5, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinite_place_int_cast,
    Nat.cast_natAbs, Int.cast_abs]
  have hProdBound : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left hProdBound (abs_nonneg _)).trans (mul_one _).le

end SelectionBounds

section Laws
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private def pairParameterField (P : Pair) (T : Fin P.n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) : IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := hT

private theorem alg_of_size_inv (hL : Size2.BoxEstimates G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a : P.K} (ha : AlgOfSize2 h (P.x ∘ T) a) : AlgOfSize2 (G h) (P.x ∘ T) a⁻¹ :=
  (hL.1 (pairParameterField P T hT) h a a ha ha).2.2.2.1

private theorem alg_of_size_mul (hL : Size2.BoxEstimates G) (hT : AlgebraicIndependent ℚ (P.x ∘ T)) {h : ℕ}
    {a b : P.K} (ha : AlgOfSize2 h (P.x ∘ T) a) (hb : AlgOfSize2 h (P.x ∘ T) b) :
    AlgOfSize2 (G h) (P.x ∘ T) (a * b) :=
  (hL.1 (pairParameterField P T hT) h a b ha hb).2.1

private theorem alg_of_size_of_bounded_quotient (hL : Size2.BoxEstimates G) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    {h : ℕ} {ι : Type} {w : ι → P.K} {x : P.K} (hw : ∀ l, AlgOfSize2 h (P.x ∘ T) (w l))
    (hx : QuotOfSize2 h w x) : AlgOfSize2 (G h) (P.x ∘ T) x :=
  (hL.2.1 (pairParameterField P T hT) h ι).1 w x hw hx

private theorem n_le_add_one_of_pair_bounded {g : ℕ} (hP : PairBounded2 g P T) : P.n ≤ g + 1 := by
  have h := Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  simp only [Fintype.card_fin] at h
  have := hP.1
  omega

private theorem alg_of_size_log_jacobian2 (hG : Good G) (hL : Size2.BoxEstimates G) {g : ℕ}
    (hP : PairBounded2 g P T) (hD : IsAdmissiblePair2 P T) (v : Fin P.n → P.K)
    (hWitness : ∀ i, AlgOfSize2 (G g) (P.x ∘ T) (v i)) :
    AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 v) := by
  have hn : P.n ≤ G g := (n_le_add_one_of_pair_bounded hP).trans (by have := (linear_and_two_pow_and_three_le_growth hG g).1; omega)
  have hDerivative : ∀ i j, AlgOfSize2 (G (G g)) (P.x ∘ T) (P.shiftDerivation j (v i)) := fun i j => by
    refine hL.2.2.2.2.2.2.2.1 (pairParameterField P T hP.2.1) (G g) (P.shiftDerivation j) (v i)
      ⟨(Fintype.card_fin P.n).trans_le hn, (Fintype.card_fin P.n).trans_le hn, fun l => ?_⟩ (hWitness i)
    refine alg_of_size_mono2 (alg_of_size_one_of_eq_int_cast _ (c := if (show Fin P.n from l) = j then 1 else 0)
      (by split_ifs <;> simp) ?_) (by have := (linear_and_two_pow_and_three_le_growth hG g).2.2; omega)
    change P.shiftDerivation j (P.x (T l)) = _
    rw [hD l j]
    split_ifs <;> simp <;> rfl
  have hEntryBound : ∀ i j, AlgOfSize2 (G (G (G g))) (P.x ∘ T)
      (Matrix.of (fun i j => P.shiftDerivation j (v i) / v i) i j) := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact alg_of_size_mul hL hP.2.1 (hDerivative i j) (alg_of_size_inv hL hP.2.1 (hWitness i))
  exact (hL.2.1 (pairParameterField P T hP.2.1) (G (G (G g))) (Fin P.n)).2 _
    (by simpa using hn.trans (iterate_le_iterate_of_le28 hG (show 1 ≤ 3 by norm_num) g)) hEntryBound

private theorem alg_of_size_period_coordinate (hG : Good G) (hL : Size2.BoxEstimates G) {g : ℕ}
    (hP : PairBounded2 g P T) (hD : IsAdmissiblePair2 P T) {m k N : ℕ} {f : Fin N → P.K}
    (C : importedCharts.PeriodRepresentation P m k f) (hC : PeriodRepresentationSized g C) (i : Fin N) :
    AlgOfSize2 (G^[5] g) (P.x ∘ T) (f i) := by
  classical
  have hT := hP.2.1
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.chart2 t = 0),
      chartEval2 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : chartEval2 P (C.chart2 t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold chartEval2 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hGFourth : G g ≤ G^[4] g := iterate_le_iterate_of_le28 hG (show 1 ≤ 4 by norm_num) g
  have hIterBound2 : g ≤ G^[4] g := (id_le_growth hG g).trans hGFourth
  have hFourMulBound : 4 * g ≤ G^[4] g := (by have := (linear_and_two_pow_and_three_le_growth hG g).1; omega : 4 * g ≤ G g).trans hGFourth
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.pairing_radical_bound × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.chart2 t)) fun j => P.x j / P.x (C.chart2 t))
      fun q => P.logJacobian2 (C.u t q.1 q.2)
  have hW : ∀ l, AlgOfSize2 (G^[4] g) (P.x ∘ T) (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact alg_of_size_mono2 (hP.2.2.1 (C.chart2 t)) hIterBound2
    · change AlgOfSize2 _ _ (P.x j / P.x (C.chart2 t))
      rw [div_eq_mul_inv]
      exact alg_of_size_mono2 (alg_of_size_mul hL hT (alg_of_size_mono2 (hP.2.2.1 j) (id_le_growth hG g))
        (alg_of_size_inv hL hT (hP.2.2.1 (C.chart2 t))))
        (iterate_le_iterate_of_le28 hG (show 2 ≤ 4 by norm_num) g)
    · exact alg_of_size_log_jacobian2 hG hL hP hD _ fun i =>
        alg_of_size_of_bounded_quotient hL hT hP.2.2.1 (hC.2.2.2 t a l i)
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
    refine (Nat.mul_le_mul ((coeff_norm_rename_le5 _ _).trans (hC.2.2.1 t i a).2)
      ((coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have hCardLePow : C.pairing_radical_bound ≤ 2 ^ g :=
    (show C.pairing_radical_bound ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  refine Function.iterate_succ_apply' G 4 g ▸ alg_of_size_of_bounded_quotient hL hT hW ⟨_, _,
    bounded_mono111 (⟨hPolyEq.trans (by have := hC.1; omega), hPolyProp.trans ?_⟩ : Bounded2 (4 * g) _) hFourMulBound,
    bounded_mono111 (bounded_rename21 (Sum.inl ∘ some) (hC.2.1 t).1) hIterBound2, ?_, ?_⟩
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

end Laws

theorem period_cover_of_box_estimates : PeriodChartBoundOfBoxEstimates := by
  classical
  intro G G' hLift2 hL g P T m k N f C hf hP hD hC
  have hG := hLift2.1
  have hT := hP.2.1
  have hComp2 : ∀ {i x}, i ≤ 99 → AlgOfSize2 (G^[i] g) (P.x ∘ T) x → AlgOfSize2 (G' g) (P.x ∘ T) x :=
    fun hi hx => alg_of_size_mono2 hx ((iterate_le_iterate_of_le28 hG hi g).trans (hLift2.2 g))
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, hjZero⟩ := P.proper
  have hu : ∀ t a l i, AlgOfSize2 (G g) (P.x ∘ T) (C.u t a l i) :=
    fun t a l i => alg_of_size_of_bounded_quotient hL hT hP.2.2.1 (hC.2.2.2 t a l i)
  have hIndexJ : ∀ t a l, AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 (C.u t a l)) :=
    fun t a l => alg_of_size_log_jacobian2 hG hL hP hD _ (hu t a l)
  set a := G g with ha
  have hga : 4 * g + 4 ≤ a := (linear_and_two_pow_and_three_le_growth hG g).1
  have hArith2 : 2 ^ g ≤ a := (linear_and_two_pow_and_three_le_growth hG g).2.1
  have hA7 : 1 ≤ a := by omega
  have hcb := hC.1
  have hpb := hP.1
  have hna : P.n ≤ a := (n_le_add_one_of_pair_bounded hP).trans (by omega)
  have hgg : 100 * a ^ 5 ≤ G' g :=
    (hundred_mul_pow_five_le_second_iterate hG (by have := C.den_pos; omega)).trans
      ((iterate_le_iterate_of_le28 hG (show 2 ≤ 99 by norm_num) g).trans (hLift2.2 g))
  have hPowLe2 : a ≤ a ^ 5 := le_self_pow₀ hA7 (by norm_num)
  have hCoeffLe5 : a ^ 3 ≤ a ^ 5 := Nat.pow_le_pow_right hA7 (by norm_num)
  have hPowerEstimate5 : a ^ 4 ≤ a ^ 5 := Nat.pow_le_pow_right hA7 (by norm_num)
  let e := (Fintype.equivFin
    {q : Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m // P.logJacobian2 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m) ⊕ (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m)) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n) ⊕
        (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.logJacobian2 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.logJacobian2 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2)
            fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, Finset.univ.image gen, ?_, ⟨?_, ?_⟩,
    fun i => Finset.mem_image.2 ⟨.inr (.inl (.inl i)), Finset.mem_univ _, rfl⟩,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    have hn : Fintype.card {q : Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m //
        P.logJacobian2 (C.u q.1 q.2.1 q.2.2) ≠ 0} ≤ a * (a * a) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp only [Fintype.card_prod, Fintype.card_fin]
      gcongr <;> omega
    have hR : C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1) ≤ a * (a * a * a * a + 1) := by
      gcongr <;> omega
    have : a * (a * a) = a ^ 3 := by ring
    have : a * (a * a * a * a + 1) = a ^ 5 + a := by ring
    linarith
  ·
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc _ ≤ (a + a) + ((a + 2) + ((a * (a * a) + a * (a * a)) +
          (a * (a * (a * a)) + a * (a * (a * a))))) := by gcongr <;> omega
      _ ≤ 100 * a ^ 5 := by
        have : a * (a * a) = a ^ 3 := by ring
        have : a * (a * (a * a)) = a ^ 4 := by ring
        nlinarith
      _ ≤ G' g := hgg
  ·
    intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rcases q with ((b | b) | ((i | (_ | _)) | ((q | q) | (q | q))))
    · exact hComp2 (i := 0) (by norm_num) (hP.2.2.1 b)
    · exact hComp2 (i := 1) (by norm_num) (alg_of_size_inv hL hT (hP.2.2.1 b))
    · exact hComp2 (by norm_num) (alg_of_size_period_coordinate hG hL hP hD C hC i)
    · refine hComp2 (i := 2) (by norm_num) (alg_of_size_inv hL hT (alg_of_size_of_bounded_quotient hL hT hP.2.2.1
        ⟨P.g j₀, 1, hP.2.2.2 j₀, ⟨by simp, ?_⟩, by simp, by simp⟩))
      change coeffNatAbsSum5 (1 : MvPolynomial (Fin (P.M + 1)) ℤ) ≤ 2 ^ g
      rw [coeff_l1_norm_one]
      exact Nat.one_le_two_pow
    · exact hComp2 (i := 6) (by norm_num)
        (alg_of_size_inv hL hT (alg_of_size_period_coordinate hG hL hP hD C hC i₀))
    · exact hComp2 (by norm_num) (hIndexJ _ _ _)
    · exact hComp2 (i := 5) (by norm_num) (alg_of_size_inv hL hT (hIndexJ _ _ _))
    · exact hComp2 (i := 1) (by norm_num) (hu _ _ _ _)
    · exact hComp2 (i := 2) (by norm_num) (alg_of_size_inv hL hT (hu _ _ _ _))
  ·
    intro F _ _ z hImageMem17
    have mem : ∀ q, gen q ∈ z.A := fun q => hImageMem17 _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
    have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
    have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
    have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
    have hJ4 : ∀ t a l, P.logJacobian2 (C.u t a l) ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
    have hJi : ∀ t a l, (P.logJacobian2 (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
    have hum : ∀ t a l i, C.u t a l i ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
    have hy : z.val (f i₀) ≠ 0 := (val_inv_and_ne_zero3 z (hf i₀) hfi hi₀).2
    choose finBase finCoeff constantH2 hbF huF using fun w : FinitePlace F =>
      exists_finite_place_chart_bounds P C z hx hxi hf hJ4 hum hui hy
        (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose infBase aI infBound hB7 using fun w : InfinitePlace F =>
      exists_infinite_place_chart_bounds P C z hx hxi hf hJ4 hy
        (R := C.den * (C.hPair6 * C.pairing_radical_bound * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (paddedTensor := 2 ^ g) w
        (fun t ξ hξ => (infinite_place_aeval_le_coeff_norm w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (infinite_place_aeval_le_coeff_norm w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inv_and_ne_zero3 z (hJ4 _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (val_inv_and_ne_zero3 z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(infBase w, aI w, l), infBound w l⟩, fun l w => e.symm ⟨(finBase w, finCoeff w, l), constantH2 w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).2]
      exact (val_inv_and_ne_zero3 z (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).1 hgi hjZero).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hB7 w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
