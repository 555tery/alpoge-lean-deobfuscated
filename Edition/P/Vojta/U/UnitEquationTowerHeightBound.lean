/- Reading edition
Bounds the height of a point x with 1+Σxᵢ, using linear polynomial systems, tangent
log-minors and tower-type constants, by roughly (1+1/(g+1)) times the bad-place norm
contribution plus a constant.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta
open Fintype (card)

namespace UnitEquationHeightStatement

private theorem tower_add (h k x : ℕ) : expTower (h + k) x = expTower h (expTower k x) := by
  induction h with
  | zero => simp [StatementData.expTower]
  | succ h ih => rw [Nat.add_right_comm, StatementData.expTower, ih, StatementData.expTower]

private theorem tower_monotone (h : ℕ) : Monotone (expTower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem le_tower (h x : ℕ) : x ≤ expTower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem tower_add_one_le_tower_succ_input (h x : ℕ) : expTower h x + 1 ≤ expTower h (x + 1) := by
  induction h with
  | zero => simp [StatementData.expTower]
  | succ h ih =>
    rw [StatementData.expTower, StatementData.expTower]
    calc 2 ^ expTower h x + 1 ≤ 2 ^ expTower h x * 2 := by have := Nat.one_le_two_pow (n := expTower h x); omega
      _ = 2 ^ (expTower h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ expTower h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem two_mul_tower_succ_le (h x : ℕ) : 2 * expTower (h + 1) x ≤ expTower (h + 1) (x + 1) := by
  rw [StatementData.expTower, StatementData.expTower]
  calc 2 * 2 ^ expTower h x = 2 ^ (expTower h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ expTower h (x + 1) := Nat.pow_le_pow_right (by norm_num) (tower_add_one_le_tower_succ_input h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem stageBound_le_tower_five (n d β : ℕ) : tangentMinorTowerBound (n + d) β ≤ expTower 5 (top n d β) := by
  unfold tangentMinorTowerBound top
  rw [show (5 : ℕ) = 4 + 1 from rfl, tower_add]
  refine tower_monotone 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = expTower 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem top_add_two_le_cube_bound {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem stageBound_le_finalConstant {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    tangentMinorTowerBound (n + d) (2 * (g + 1)) ≤ arithmeticTowerBound g :=
  (stageBound_le_tower_five n d _).trans (tower_monotone 5 (by have := top_add_two_le_cube_bound hn hd; omega))

private theorem two_mul_degree_term_le_finalConstant {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + tangentMinorTowerBound (n + d) (2 * (g + 1))) ≤ arithmeticTowerBound g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := stageBound_le_tower_five n d (2 * (g + 1))
  rw [← hA] at hT
  have hUpper : d * (n + 1) ≤ expTower 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (le_tower 5 A)
  have h4 : 4 * expTower 5 A ≤ expTower 5 (A + 2) := by
    have h1 := two_mul_tower_succ_le 4 A
    have h2 := two_mul_tower_succ_le 4 (A + 1)
    have h3 : 2 * expTower 5 A ≤ expTower 5 (A + 1) := h1
    have hTLe : 2 * expTower 5 (A + 1) ≤ expTower 5 (A + 2) := h2
    omega
  have hB : expTower 5 (A + 2) ≤ arithmeticTowerBound g := tower_monotone 5 (top_add_two_le_cube_bound hn hd)
  set T := expTower 5 A
  set S := tangentMinorTowerBound (n + d) (2 * (g + 1))
  omega

private theorem sum_nat_abs_coeff_add_le5 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeff_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem coeffAbsSum_one_add_sum_X_le {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (sum_nat_abs_coeff_add_le5) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := sum_nat_abs_coeff_add_le5 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem totalDegree_one_add_sum_X_le {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem bounded_one_add_sum_X {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded2 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_one_add_sum_X_le f).trans (by omega),
    (coeffAbsSum_one_add_sum_X_le f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem one_add_sum_X_ne_zero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def coordinatePoly (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def linearFactor2 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - coordinatePoly n k

private theorem bounded_relationPoly2 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : Bounded2 b (linearFactor2 n k) := by
  classical
  have hdeg : (coordinatePoly n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact totalDegree_one_add_sum_X_le _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (coordinatePoly n k).support, ((coordinatePoly n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact coeffAbsSum_one_add_sum_X_le _
    | some i => simp [coordinatePoly, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold linearFactor2
  rw [sub_eq_add_neg]
  refine (sum_nat_abs_coeff_add_le5 _ _).trans ?_
  rw [sum_nat_abs_coeff_neg]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def oneAddSumCoords {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def replaceIndexWithNone {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def dualBasisEntry {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem det_dualBasisMatrix_eq_one {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (dualBasisEntry s (replaceIndexWithNone k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (dualBasisEntry s (replaceIndexWithNone none t) : F)) = 1 := by
      ext s t
      simp [dualBasisEntry, replaceIndexWithNone, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (dualBasisEntry s (replaceIndexWithNone (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [dualBasisEntry, replaceIndexWithNone, Matrix.mul_apply]
        · simp [dualBasisEntry, replaceIndexWithNone, Matrix.mul_apply, hs]
      · simp [dualBasisEntry, replaceIndexWithNone, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

private theorem tangentLogMinor_eq_div_prod {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : tangentLogMinor z dualBasisEntry (replaceIndexWithNone k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => dualBasisEntry s (replaceIndexWithNone k t) / z (replaceIndexWithNone k t)) =
      (Matrix.of fun s t : Fin n => (dualBasisEntry s (replaceIndexWithNone k t) : F)) *
        Matrix.diagonal fun t => (z (replaceIndexWithNone k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [tangentLogMinor, hM, Matrix.det_mul, det_dualBasisMatrix_eq_one, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [replaceIndexWithNone, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (replaceIndexWithNone (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [replaceIndexWithNone]
      · exact Finset.prod_congr rfl fun t ht => by simp [replaceIndexWithNone, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

private theorem logHeight_eq_zero_of_signs2 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have hyNeZero : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have hSupOne : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq hyNeZero]
  simp [hSupOne]

private def projectiveCoeff {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem logHeight_cons_one_le {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (oneAddSumCoords x) := by
  have hA : logHeight (projectiveCoeff (F := F) n) = 0 := by
    refine logHeight_eq_zero_of_signs2 _ (fun e => ?_) (0, none) (by simp [projectiveCoeff])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [projectiveCoeff, hj]
    · by_cases hj : j = 0
      · simp [projectiveCoeff, hj]
      · by_cases h : j = i.succ <;> simp [projectiveCoeff, hj, h]
  have hy : (fun j => ∑ k, projectiveCoeff n (j, k) * oneAddSumCoords x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [projectiveCoeff, oneAddSumCoords, Fintype.sum_option]
    | succ i => simp [projectiveCoeff, oneAddSumCoords, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (projectiveCoeff (F := F) n) (oneAddSumCoords x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

private theorem log_norm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ importedCharts.logNorm2 w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem finite_nonunit_places2 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, oneAddSumCoords x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem exists_tangent_log_minors_with_sum_bound {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, oneAddSumCoords x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, tangentLogMinor (oneAddSumCoords x) dualBasisEntry (a w) ≠ 0) ∧ (∀ w, tangentLogMinor (oneAddSumCoords x) dualBasisEntry (b w) ≠ 0) ∧
      logHeight (oneAddSumCoords x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        importedCharts.logNorm2 w ≤ placeLogSum (tangentLogMinor (oneAddSumCoords x) dualBasisEntry) (fun I s => oneAddSumCoords x (I s)) a b := by
  set z := oneAddSumCoords x with hDef9
  set P := ∏ k, z k with hPDef10
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with hJDef2
  have hJNeZero : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, tangentLogMinor z dualBasisEntry (replaceIndexWithNone k) = J k := tangentLogMinor_eq_div_prod z hz
  choose maxIndex2 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw hWeightAux2 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => replaceIndexWithNone (maxIndex2 v), fun w => replaceIndexWithNone (kw w), fun v => by rw [hJ']; exact hJNeZero _,
    fun w => by rw [hJ']; exact hJNeZero _, ?_⟩
  have hfin := finite_nonunit_places2 x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), importedCharts.logNorm2 w =
      ∑ w ∈ S, importedCharts.logNorm2 w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have hzUnitOutside : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have hJSupOne : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [hPDef10, map_prod]; exact Finset.prod_eq_one fun k _ => hzUnitOutside w hw k
    simp [hJDef2, map_div₀, hzUnitOutside w hw, hwP]
  have hInfSupPos : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (hJNeZero none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have hFinSupPos : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (hJNeZero none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have hJEq : J = P⁻¹ • z := funext fun k => by simp [hJDef2, div_eq_inv_mul]
    have hJNe : J ≠ 0 := fun h => hJNeZero none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← hJEq, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hJNe, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hInfSupPos v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (hFinSupPos w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (hInfSupPos v).ne'), Real.log_prod (fun w _ => (hFinSupPos w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra hwAux4
      exact hw (hJSupOne w hwAux4)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ importedCharts.logNorm2 w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, importedCharts.logNorm2 w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra hwAux4
      exact hw (by simp [hJSupOne w hwAux4, hc0 w hwAux4])
  rw [placeLogSum]
  simp only [hJ', hkv, hWeightAux2]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact log_norm_nonneg w
  · simp [hzUnitOutside w hw]

private theorem logHeight_coord_le_logHeight_cons {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem offLinesRelation_eq {n : ℕ} (k : Option (Fin n)) : off_lines_criterion (linearFactor2 n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [off_lines_criterion, linearFactor2, coordinatePoly, map_sum]

private theorem tangent_relation_system {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    IsTangentData (off_lines_criterion (linearFactor2 n)) (Sum.elim x (oneAddSumCoords x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => dualBasisEntry s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [offLinesRelation_eq, oneAddSumCoords, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (oneAddSumCoords x)) (pderiv (Sum.inr j) (off_lines_criterion (linearFactor2 n) i))) = 1 := by
      ext i j
      cases i <;> simp [offLinesRelation_eq, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [offLinesRelation_eq, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      dualBasisEntry, Finset.sum_ite_eq, Finset.filter_eq']

private theorem bounded_mono42 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded2 e H) (he : e ≤ e') :
    Bounded2 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem absorb_inductive_height_bound {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (affine_height_le_projection_add_const : T - N ≤ FS)
    (hFSBound2 : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (hNLe12 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have hLogLeSucc : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with hAlphaEq2
  have hα0 : 0 ≤ α := by positivity
  have hNormPos8 : α * n ≤ 1 / (g + 2) := by
    rw [hAlphaEq2, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hScaledSum : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hNormPos8 hY)
  set K : ℝ := d * Real.log (n + 1) + s with hKEq
  have hLogNonneg : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have hYLe4 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have hYAux : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have hYEq : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [hYEq]
    exact mul_le_mul_of_nonneg_left hYLe4 (by positivity)
  have hdAux2 : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left hLogLeSucc (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have hgAux16 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [hKEq]; linarith
      _ ≤ c := hC
  rw [mul_add] at hYAux
  linarith

end UnitEquationHeightStatement

open UnitEquationHeightStatement in
theorem unit_equation_height_bound : UnitEquationHeightStatement := by
  intro _ hD g n hn F _ _ hDetNe6 x
  have hgAux6 : g + 2 ≤ arithmeticTowerBound g := by
    unfold arithmeticTowerBound
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (le_tower 5 _)
  by_cases hz : ∃ k, oneAddSumCoords x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize arithmeticTowerBound g = c at hgAux6
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, one_add_sum_X_ne_zero id, bounded_one_add_sum_X (by omega) id, ?_⟩
      simpa [oneAddSumCoords] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, bounded_X (by omega) i, by simpa [oneAddSumCoords] using hk⟩
  push Not at hz
  clear hgAux6
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have hNLe12 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (linearFactor2 n) (by simp) (by simp; omega) (bounded_relationPoly2 hn2) F
    (Sum.elim x (oneAddSumCoords x)) _ (tangent_relation_system x)
  clear hD
  rcases hQ with hE | imported_bound_spec
  · left
    obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hE
    exact ⟨H, hHNonneg, bounded_mono42 hErrorBound (stageBound_le_finalConstant hn hDetNe6), hHx⟩
  right
  obtain ⟨a, b, ha, hb, affine_height_le_projection_add_const⟩ := exists_tangent_log_minors_with_sum_bound x hz
  have hFSBound2 := imported_bound_spec (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear imported_bound_spec
  change placeLogSum (tangentLogMinor (oneAddSumCoords x) dualBasisEntry) (fun I s => oneAddSumCoords x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (tangentMinorTowerBound (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at hFSBound2
  have hC := two_mul_degree_term_le_finalConstant hn hDetNe6
  generalize tangentMinorTowerBound (n + finrank ℚ F) (2 * (g + 1)) = s at hC hFSBound2
  generalize arithmeticTowerBound g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => logHeight_coord_le_logHeight_cons x i
  exact absorb_inductive_height_bound (logHeight_nonneg _) hS1 (logHeight_cons_one_le x) affine_height_le_projection_add_const hFSBound2 (by exact_mod_cast hNLe12)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end ArithmeticCore.V.AtlasAssembly
