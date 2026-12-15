/- Reading edition
Compares two systems of ideal generators using regular coefficient matrices and place norm
estimates to obtain the local Weil equation bound.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.A.AffineBoundAfterClearingDenominators
public import P.Arithmetic.A.AffineUnitIdealLowerBound
public import P.Arithmetic.A.AffineCoverDenominatorClearing

@[expose] public section

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.LocalWeilBoundReduction
open Variety2 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.Complete2.LocalWeilBoundReduction

section Norms
variable {F : Type} [Field F] [NumberField F]

private theorem norm_sum_le_bound_two_pow2 (hL : ProductFormulaProperties) (w : IndexSet F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have hPowBound8 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc hPowBound8)

private theorem bound_le_bound_double_prod (hL : ProductFormulaProperties) (w : IndexSet F) {m n : ℕ} (N : Fin m → Fin n → ℕ+)
    (i : Fin m) (j : Fin n) : w.bound (N i j) ≤ w.bound (∏ i, ∏ j, N i j) :=
  (bound_le_bound_prod hL w (N i) j).trans (bound_le_bound_prod hL w (fun i => ∏ j, N i j) i)

private theorem sup_norm_le_of_linear_combinations (hL : ProductFormulaProperties) (w : IndexSet F) {n m : ℕ} (u : Fin n →
    F) (v : Fin m → F)
    (c : Fin n → Fin m → F) (B : ℕ+) (hc : ∀ i j, w.norm (c i j) ≤ w.bound B) (huv : ∀ i, u i = ∑ j, c i j * v j) :
    ⨆ i, w.norm (u i) ≤ w.bound (2 ^ m * B) * ⨆ j, w.norm (v j) := by
  have hS : 0 ≤ ⨆ j, w.norm (v j) := Real.iSup_nonneg fun j => ((hL F).1 w (v j) 0).2.2.1
  have hB : 0 ≤ w.bound B := zero_le_one.trans ((hL F).2.1 w B 1).1
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS)
  rw [huv i, ((hL F).2.1 w (2 ^ m) B).2.1, bound_pow hL, mul_assoc]
  refine norm_sum_le_bound_two_pow2 hL w _ _ (mul_nonneg hB hS) fun j => ?_
  rw [((hL F).1 w _ _).1]
  exact mul_le_mul (hc i j) (le_ciSup (Finite.bddAbove_range fun j => w.norm (v j)) j) ((hL F).1 w _ 0).2.2.1 hB

private theorem log_bound_of_mutual_comparison (hL : ProductFormulaProperties) (w : IndexSet F) {l S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    {A B B' : ℕ+} (hA : |l + Real.log S'| ≤ Real.log (w.bound A)) (h₁ : S ≤ w.bound B * S')
    (h₂ : S' ≤ w.bound B' * S) : |l + Real.log S| ≤ Real.log (w.bound (A * B * B')) := by
  have hb : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have hNonzero : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hb N)).ne'
  rw [((hL F).2.1 w (A * B) B').2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (hNonzero A) (hNonzero B)) (hNonzero B'),
    Real.log_mul (hNonzero A) (hNonzero B)]
  have hZeroCase4 := Real.log_nonneg (hb B)
  have hLogNonneg42 := Real.log_nonneg (hb B')
  rcases hS.eq_or_lt with rfl | hpos
  · have h0 : S' = 0 := le_antisymm (by simpa using h₂) hS'
    subst h0
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]
  · have hPos4 : 0 < S' := by
      refine lt_of_le_of_ne hS' fun h0 => ?_
      rw [← h0, mul_zero] at h₁
      linarith
    have l₁ : Real.log S ≤ Real.log (w.bound B) + Real.log S' := by
      rw [← Real.log_mul (hNonzero B) hPos4.ne']
      exact Real.log_le_log hpos h₁
    have l₂ : Real.log S' ≤ Real.log (w.bound B') + Real.log S := by
      rw [← Real.log_mul (hNonzero B') hpos.ne']
      exact Real.log_le_log hPos4 h₂
    rw [abs_le] at hA ⊢
    constructor <;> linarith [hA.1, hA.2]

end Norms

variable {k : Type} [Field k] {V : Variety2 k}

private theorem mem_idealGerms_of_generatesIdealOn {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : GeneratesIdealOn Y U h) {x : V.X} (hx : x ∈ U.1) (i : Fin n) : h i ∈ idealGerms Y x := by
  classical
  refine (hh x hx (h i)).2 ⟨Pi.single i 1, fun j => ?_, by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]
  split_ifs
  exacts [(localRing2 x).one_mem, (localRing2 x).zero_mem]

private theorem isRegularAt_of_mem_idealGerms {Y : V.X.IdealSheafData} {x : V.X} {f : V.K} (hf : f ∈ idealGerms Y x) :
    IsRegularAt2 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

private theorem exists_regular_transition_generators {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {n m : ℕ} {h : Fin n → V.K}
    {h' : Fin m → V.K} (hh : GeneratesIdealOn Y U h) (hh' : GeneratesIdealOn Y U' h') {x : V.X} (hx : x ∈ U.1)
    (hx' : x ∈ U'.1) : ∃ C : Fin n → Fin m → V.K, (∀ i j, IsRegularAt2 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * h' j := by
  choose C hC hsum using fun i => (hh' x hx' (h i)).1 (mem_idealGerms_of_generatesIdealOn hh hx i)
  exact ⟨C, hC, hsum⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds.LocalWeilBoundReduction

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open Variety2 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.Complete2.LocalWeilBoundReduction
    ArithmeticCore.Complete2.IdealSheafHeightBounds.LocalWeilBoundReduction

theorem local_weil_bound_reduction : LocalWeilBoundReduction := by
  intro hL hB _ k _ _ V Y l U n h s t hW hh ht N
  by_cases hNonzero : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNonzero⟩
  choose LiftsCompatibly hxPolar hx hStab2 hLim2 hxU hhx htx hMulX using hW
  have hCoeffBound : ∀ x, ∃ (C : Fin n → Fin (hxPolar x) → V.K) (D : Fin (hxPolar x) → Fin n → V.K), x ∈ U.1 →
      ((∀ i j, IsRegularAt2 x (C i j)) ∧ ∀ i, h i = ∑ j, C i j * hx x j) ∧
      ((∀ j i, IsRegularAt2 x (D j i)) ∧ ∀ j, hx x j = ∑ i, D j i * h i) := by
    intro x
    by_cases hxMemOpen : x ∈ U.1
    · obtain ⟨C, hC⟩ := exists_regular_transition_generators hh (hhx x) hxMemOpen (hxU x)
      obtain ⟨D, hD⟩ := exists_regular_transition_generators (hhx x) hh (hxU x) hxMemOpen
      exact ⟨C, D, fun _ => ⟨hC, hD⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hxMemOpen⟩
  choose C D hCD using hCoeffBound
  have hO : ∀ x, ∃ O : V.X.Opens, x ∈ O ∧ O ≤ (LiftsCompatibly x).1 ∧ (x ∈ U.1 → ∀ y ∈ O,
      (∀ i j, IsRegularAt2 y (C x i j)) ∧ ∀ j i, IsRegularAt2 y (D x j i)) := by
    intro x
    by_cases hxMemOpen : x ∈ U.1
    · obtain ⟨O₁, h₁, hLocal14⟩ := exists_open_isRegularAt_of_finite (fun p : Fin n × Fin (hxPolar x) => C x p.1 p.2)
        fun p => (hCD x hxMemOpen).1.1 p.1 p.2
      obtain ⟨O₂, h₂, hLocalPrime⟩ := exists_open_isRegularAt_of_finite (fun p : Fin (hxPolar x) × Fin n => D x p.1 p.2)
        fun p => (hCD x hxMemOpen).2.1 p.1 p.2
      exact ⟨O₁ ⊓ O₂ ⊓ (LiftsCompatibly x).1, ⟨⟨h₁, h₂⟩, hxU x⟩, inf_le_right,
        fun _ y hy => ⟨fun i j => hLocal14 y hy.1.1 (i, j), fun j i => hLocalPrime y hy.1.2 (j, i)⟩⟩
    · exact ⟨(LiftsCompatibly x).1, hxU x, le_rfl, fun h' => absurd h' hxMemOpen⟩
  choose O hXIntegral hBlockU hRegular26 using hO
  obtain ⟨m, xa, g, c, hxa, hreg, hsum, hPowBound8⟩ := exists_finite_cover_clearing_powers U O hNonzero fun x _ => hXIntegral x
  obtain ⟨M, hM⟩ := exists_large_generator_of_unit_ideal hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have gradedPiece : ∀ (a : Fin m) (f : V.K), (∀ y ∈ U.1, y ∈ O (xa a) → IsRegularAt2 y f) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∈ U.1 →
        IsRegularAt2 P.pt f → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value2 (g a)) →
          w.norm (P.value2 f) ≤ w.bound N' := by
    intro a f hf
    obtain ⟨e, he⟩ := hPowBound8 a f hf
    exact bound_of_regular_pow_mul hL hB ht (fun y hy => (hreg a y hy).1) he N M
  have htRegular : ∀ x (j : Fin (hStab2 x)), ∀ y ∈ (LiftsCompatibly x).1, IsRegularAt2 y (hLim2 x j) := fun x j =>
    (htx x (hLim2 x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose NT hTBound using fun a (j : Fin (hStab2 (xa a))) =>
    gradedPiece a (hLim2 (xa a) j) fun y _ hy => htRegular _ j y (hBlockU _ hy)
  choose defect2 weight_bound using fun a (i : Fin n) (j : Fin (hxPolar (xa a))) =>
    gradedPiece a (C (xa a) i j) fun y _ hy => (hRegular26 _ (hxa a) y hy).1 i j
  choose IsGenericPair hND using fun a (j : Fin (hxPolar (xa a))) (i : Fin n) =>
    gradedPiece a (D (xa a) j i) fun y _ hy => (hRegular26 _ (hxa a) y hy).2 j i
  choose crossPairing hSubschemeNoetherian using fun a => hMulX (xa a) (∏ j, NT a j)
  refine ⟨∏ a, crossPairing a * (2 ^ hxPolar (xa a) * ∏ i, ∏ j, defect2 a i j) * (2 ^ n * ∏ j, ∏ i, IsGenericPair a j i),
    fun F _ _ _ P w hU4 hPLeY hPAux => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w hU4 hPAux
  have hga : IsUnitAt2 P.pt (g a) := by
    refine P.value_ne_zero_iff_isUnitAt.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hProdMem2 : P.pt ∈ O (xa a) := (hreg a P.pt hU4).2.2 hga
  have hPx : P.pt ∈ (LiftsCompatibly (xa a)).1 := hBlockU _ hProdMem2
  have hW7 := hSubschemeNoetherian a F P w hPx hPLeY fun j =>
    (hTBound a j F P w hU4 (htRegular _ j _ hPx) hPAux ha).trans (bound_le_bound_prod hL w (NT a) j)
  have hCP := (hRegular26 _ (hxa a) _ hProdMem2).1
  have hDBound3 := (hRegular26 _ (hxa a) _ hProdMem2).2
  have hMem19 : ∀ i, IsRegularAt2 P.pt (h i) := fun i =>
    isRegularAt_of_mem_idealGerms (mem_idealGerms_of_generatesIdealOn hh hU4 i)
  have hRegularAll : ∀ j, IsRegularAt2 P.pt (hx (xa a) j) := fun j =>
    isRegularAt_of_mem_idealGerms (mem_idealGerms_of_generatesIdealOn (hhx _) hPx j)
  have h₁ := sup_norm_le_of_linear_combinations hL w (fun i => P.value2 (h i)) (fun j => P.value2 (hx (xa a) j))
    (fun i j => P.value2 (C (xa a) i j)) (∏ i, ∏ j, defect2 a i j)
    (fun i j => (weight_bound a i j F P w hU4 (hCP i j) hPAux ha).trans (bound_le_bound_double_prod hL w (defect2 a) i j))
    fun i => by
      rw [(hCD _ (hxa a)).1.2 i, value_sum3 P _ fun j => (localRing2 P.pt).mul_mem (hCP i j) (hRegularAll j)]
      exact Finset.sum_congr rfl fun j _ => P.value_mul7 (hCP i j) (hRegularAll j)
  have h₂ := sup_norm_le_of_linear_combinations hL w (fun j => P.value2 (hx (xa a) j)) (fun i => P.value2 (h i))
    (fun j i => P.value2 (D (xa a) j i)) (∏ j, ∏ i, IsGenericPair a j i)
    (fun j i => (hND a j i F P w hU4 (hDBound3 j i) hPAux ha).trans (bound_le_bound_double_prod hL w (IsGenericPair a) j i))
    fun j => by
      rw [(hCD _ (hxa a)).2.2 j, value_sum3 P _ fun i => (localRing2 P.pt).mul_mem (hDBound3 j i) (hMem19 i)]
      exact Finset.sum_congr rfl fun i _ => P.value_mul7 (hDBound3 j i) (hMem19 i)
  have hBase4 : 1 ≤ w.bound (crossPairing a * (2 ^ hxPolar (xa a) * ∏ i, ∏ j, defect2 a i j) * (2 ^ n * ∏ j, ∏ i, IsGenericPair a j i)) :=
    ((hL F).2.1 w _ 1).1
  exact (log_bound_of_mutual_comparison hL w (Real.iSup_nonneg fun i => ((hL F).1 w _ 0).2.2.1)
    (Real.iSup_nonneg fun j => ((hL F).1 w _ 0).2.2.1) hW7 h₁ h₂).trans
    (Real.log_le_log (one_pos.trans_le hBase4) (bound_le_bound_prod hL w
      (fun a => crossPairing a * (2 ^ hxPolar (xa a) * ∏ i, ∏ j, defect2 a i j) * (2 ^ n * ∏ j, ∏ i, IsGenericPair a j i)) a))

end ArithmeticCore.Complete2.IdealSheafHeightBounds
