/- Reading edition
Shows monic polynomials over L⟦t⟧ with suitably nonvanishing coefficient data split into
linear factors with distinct constant terms. Also defines log-ratio root bounds and
congruence statements, then assembles the inductive degree steps into root bounds.
-/

import P.Arithmetic.T.TangentHeightAndRootInvariantStatements

section

noncomputable section
namespace ArithmeticCore.One
open Polynomial

namespace SplittingFromRootLiftAndCompanion

variable {L : Type} [Field L] [CharZero L]

def HasNormalizedRootFactorization (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
      (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

omit [CharZero L] in
theorem root_eq_zero_of_constant_coeff_eq_zero {n : ℕ} {g : (PowerSeries L)[X]} (hg : HasNormalizedRootFactorization n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])

theorem C_succ_mul_normalized_derivative {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * normalizedDerivative n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, normalizedDerivative, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem coeff_normalized_derivative {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (normalizedDerivative n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [normalizedDerivative, coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp

theorem normalized_derivative_monic_and_nat_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (normalizedDerivative n g).Monic ∧ (normalizedDerivative n g).natDegree = n := by
  have hle : (normalizedDerivative n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [coeff_normalized_derivative, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (normalizedDerivative n g).coeff n = 1 := by
    rw [coeff_normalized_derivative, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩

theorem monic_and_natDegree_eq {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (hasseDerivativeCompanionCharpoly n k g).Monic ∧ (hasseDerivativeCompanionCharpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasseDerivativeCompanionCharpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem hasseDeriv_eval_eq_zero_of_lt_rootMultiplicity {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)

theorem exists_constant_coeff_eq_derivative_root {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : normalizedDerivative n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← C_succ_mul_normalized_derivative, hb, IsRoot.def, eval_map, eval₂_mul,
      eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩

theorem eval_hasseDeriv_at_root_eq_zero (hC : SplitCompanionAevalCharpoly) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : normalizedDerivative n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (hasseDerivativeCompanionCharpoly n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [hasseDerivativeCompanionCharpoly, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem normalized_conditions_descend (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ recursiveCoeffs n (normalizedDerivative n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ recursiveCoeffs n (hasseDerivativeCompanionCharpoly n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [recursiveCoeffs] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)

theorem nonempty_lift_int (hS : PowerSeriesSimpleRootLifting) (hC : SplitCompanionAevalCharpoly) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursiveCoeffs n g, PowerSeries.coeff 0 s = 0 → s = 0) → HasNormalizedRootFactorization n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, hDegEq, hCoeffLt⟩ := normalized_conditions_descend n g hs
  have hNonzero : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases hDerivativeRoot : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, hDvd⟩ := normalized_derivative_monic_and_nat_degree hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm hDvd hDegEq
    obtain ⟨j, hj⟩ := exists_constant_coeff_eq_derivative_root hb hDerivativeRoot
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos hNonzero).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨hDeg, hcd⟩ := monic_and_natDegree_eq n i g
        refine root_eq_zero_of_constant_coeff_eq_zero (ih _ hDeg hcd (hCoeffLt i (by omega)))
            (eval_hasseDeriv_at_root_eq_zero hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasseDeriv_eval_eq_zero_of_lt_rootMultiplicity (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, hRootDvd⟩ := hS L g α hα hDerivativeRoot
    refine ⟨η, hRootDvd, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => hDerivativeRoot ((one_lt_rootMultiplicity_iff_isRoot hNonzero).mp h).2

omit [CharZero L] in
theorem eq_prod_X_sub_C_of_root_lifts [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' hNonzero => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr hNonzero).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]

omit [CharZero L] in
theorem exists_normal_form (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm

theorem hasNormalizedRootFactorization_succ [IsAlgClosed L] (hS : PowerSeriesSimpleRootLifting) (hC : SplitCompanionAevalCharpoly) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursiveCoeffs n g, PowerSeries.coeff 0 s = 0 → s = 0) → HasNormalizedRootFactorization n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : HasNormalizedRootFactorization (n + 1) g := by
  classical
  have hNonzero : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact nonempty_lift_int hS hC ih hg hd hs ((mem_roots hNonzero).mp hα)
  choose! β hβ using hlift
  have hRootsMap := eq_prod_X_sub_C_of_root_lifts hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := exists_normal_form _ hcard
  have hRootChoice : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, hRootsMap.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := hRootChoice i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (normalized_conditions_descend n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots hNonzero).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [hRootsMap, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have hAlphaZero : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← hAlphaZero, h']
  · obtain ⟨α, -, hβα, hα⟩ := hRootChoice i
    obtain ⟨α', -, hBetaEq, hα'⟩ := hRootChoice j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← hBetaEq, hij]

theorem hasNormalizedRootFactorization_of_monic [IsAlgClosed L] (hS : PowerSeriesSimpleRootLifting) (hC :
    SplitCompanionAevalCharpoly) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursiveCoeffs n g, PowerSeries.coeff 0 s = 0 → s = 0) → HasNormalizedRootFactorization n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => hasNormalizedRootFactorization_succ hS hC ih hg hd hs

end SplittingFromRootLiftAndCompanion

theorem splitting_from_root_lift_and_companion : SplittingFromRootLiftAndCompanion := fun hS hC _ _ _ _ n g hg hd hs =>
  SplittingFromRootLiftAndCompanion.hasNormalizedRootFactorization_of_monic hS hC n g hg hd hs

end ArithmeticCore.One

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

section Defs
variable {L : Type} [Field L] [CharZero L]

def LevelConstantCoeffAndLogDerivCondition (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ recursiveCoeffs n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (logDerivativeAtZero s) ≤ 1

def LevelValuationCongruence (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ recursiveCoeffs n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (logDerivativeAtZero s - ρ * e) < 1

def RootLogDerivBoundAtDegree (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → LevelConstantCoeffAndLogDerivCondition w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (logDerivativeAtZero x) ≤ B

def RootValuationCongruenceAtDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → LevelConstantCoeffAndLogDerivCondition w n g →
      LevelValuationCongruence w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) =
        (q : ℝ) ^ (-(e : ℝ)) ∧
      w (logDerivativeAtZero x - ρ * e) < 1

end Defs

def TranslatedRootLogDerivIdentity : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
      PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) *
            logDerivativeAtZero y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * logDerivativeAtZero
            ((hasseDeriv k g).eval a) = 0

def NonzeroRootHasNonzeroConstantCoeff : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
    P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def RootRescalingAtNearestCriticalPoint : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def ExistenceOfHasseCenter : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ recursiveCoeffs (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (normalizedDerivative n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (hasseDerivativeCompanionCharpoly n k g).eval ((hasseDeriv k g).eval a) = 0)

def MaxOneInvAbsFactorialMonotone : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
    (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def RootValuationOfCoeffValuations : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
    (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1),
      c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def WeightedSumLogDerivCongruence : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z matrix_point_norm_two_sided : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (matrix_point_norm_two_sided k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * matrix_point_norm_two_sided i = 0 →
  w (j - ρ * (f : L)) < 1

def RootLogDerivBoundStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → RootLogDerivBoundAtDegree w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    RootLogDerivBoundAtDegree w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def RootLogDerivIntegralStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → RootLogDerivBoundAtDegree w n 1 →
      RootLogDerivBoundAtDegree w (n + 1) 1

def RootValuationCongruenceStep : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    RootValuationCongruenceAtDegree w q ρ n → RootValuationCongruenceAtDegree w q ρ (n + 1)

def HasseCenterOfInvariantsAndCharpoly : Prop := PowerSeriesSplittingWithSeparatedRoots → SplitCompanionAevalCharpoly →
    NonzeroRootHasNonzeroConstantCoeff → ExistenceOfHasseCenter
def RootLogDerivBoundStepOfAuxiliaryBounds : Prop := CoeffBoundOfCriticalPointsAwayFromOne →
    NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity → RootRescalingAtNearestCriticalPoint →
    ExistenceOfHasseCenter →
    MaxOneInvAbsFactorialMonotone → RootLogDerivBoundStep
def RootLogDerivIntegralStepOfAuxiliaryBounds : Prop := CoeffBoundOfCriticalPointsAwayFromOne →
    NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity → RootRescalingAtNearestCriticalPoint →
    ExistenceOfHasseCenter →
    RootLogDerivIntegralStep
def RootValuationStepOfAuxiliaryBounds : Prop :=
  CoeffBoundOfCriticalPointsAwayFromOne → NonzeroRootHasNonzeroConstantCoeff → TranslatedRootLogDerivIdentity →
      RootRescalingAtNearestCriticalPoint → ExistenceOfHasseCenter → RootValuationOfCoeffValuations →
      WeightedSumLogDerivCongruence →
      RootValuationCongruenceStep

section mainHeightStatement
variable {L : Type} [Field L] [CharZero L]

private theorem root_log_deriv_bound_degree_zero (w : AbsoluteValue L ℝ) (B : ℝ) : RootLogDerivBoundAtDegree w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem root_valuation_congruence_degree_zero (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    RootValuationCongruenceAtDegree w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end mainHeightStatement

theorem root_log_deriv_bounds_of_steps (h₁ : TranslatedRootLogDerivIdentity) (h₂ : NonzeroRootHasNonzeroConstantCoeff)
    (h₃ : RootRescalingAtNearestCriticalPoint)
    (h₄ : HasseCenterOfInvariantsAndCharpoly)
    (h₅ : MaxOneInvAbsFactorialMonotone) (h₆ : RootValuationOfCoeffValuations) (h₇ : WeightedSumLogDerivCongruence)
        (h₈ : RootLogDerivBoundStepOfAuxiliaryBounds) (h₉ : RootLogDerivIntegralStepOfAuxiliaryBounds)
    (h₁₀ : RootValuationStepOfAuxiliaryBounds) :
    RootBoundsFromSplittingAndCoeffBounds := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have hCpConsequence := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hIndexWeightEq hx hx0 hsym
    have bound : ∀ m ≤ d, RootLogDerivBoundAtDegree w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact root_log_deriv_bound_degree_zero w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have hPrimeEstimate : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 →
        ∀ m ≤ d, RootValuationCongruenceAtDegree w q ρ m := by
      intro q ρ hq hqAux hna hwq hρ m
      induction m with
      | zero => intro _; exact root_valuation_congruence_degree_zero w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hIndexWeightEq hsym x hx hx0, ?_⟩
    intro q ρ hq hqAux hna hwq hρ hcong
    exact hPrimeEstimate q ρ hq hqAux hna hwq hρ n hn g hg hIndexWeightEq hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hIndexWeightEq hx hna hd hsym
    have hUnitEstimate : ∀ m ≤ d, RootLogDerivBoundAtDegree w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact root_log_deriv_bound_degree_zero w _
      | succ m ih => intro hm; exact hCpConsequence L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [logDerivativeAtZero]
    · exact hUnitEstimate n hn g hg hIndexWeightEq hsym x hx hx0

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial NumberField IsDedekindDomain ArithmeticCore.One ArithmeticCore.UniformSelection.Core
    ArithmeticCore.UniformSelection.HeightDescent

def ComplexDetColumnBound : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound

end

end
