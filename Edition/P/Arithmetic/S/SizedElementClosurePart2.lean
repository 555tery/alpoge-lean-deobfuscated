/- Reading edition
Relates bounded algebraic size to a level indexed sized predicate, choosing a minimal
level, and shows sized elements are closed under coordinates, inverses and bounded
quotients.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.S.SizedRelationsUnderEvaluationAndDescentPart2
import P.Vojta.T.TranscendenceBoundsFromDerivationsPart2
import P.Vojta.E.ElementaryAlgebraicSizeOperations
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Arithmetic.S.SmallPolynomialClosureEstimates

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates (coeff_l1_norm_neg coeff_l1_norm_add_le coeff_l1_norm_sum_le coeff_l1_norm_mul_le coeff_l1_norm_prod_le
  coeff_l1_norm_monomial)
open Fintype (card)

namespace SizedElementClosure

theorem alg_of_size_iff_sized {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    AlgOfSize2 (size L) y x ↔ Sized2 2 L y x := Iff.rfl

theorem sized_of_bounded_of_le {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : Bounded2 g P) :
    Small2 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem sized_of_alg_of_size_of_le {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : AlgOfSize2 g y x) : Sized2 2 L y x :=
  alg_of_size_iff_sized.1 (alg_of_size_mono2 hg h)

theorem size_add (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem size_le_sq_of_minimal {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [SizedClosureReduction.size_succ_eq_mul_self]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem exists_model_at_tower_stage (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, le_size g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, size_le_sq_of_minimal fun k hk => Nat.find_min ex hk⟩

theorem size_add_le_growth {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ card_weightLevel_sqrt_growth a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [size_add, card_weightLevel_sqrt_growth]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem algOfSize_of_sized {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : Sized2 2 (L + c) y x) :
    AlgOfSize2 (card_weightLevel_sqrt_growth a g) y x :=
  alg_of_size_mono2 (size_add_le_growth hL hc) (alg_of_size_iff_sized.2 h)

theorem endpointCutWeight_eq (a : ℕ) : endpointCutWeight (a + 3) 1 = 1000 * (a + 4) := by
  unfold endpointCutWeight
  ring

theorem sq_add_four_le_two_pow (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem le_two_pow_of_le_add_two_sq {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (sq_add_four_le_two_pow a))

theorem coeff_l1_norm_x2 {ι : Type} (i : ι) : coeffNatAbsSum5 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, coeff_l1_norm_monomial]
  rfl

theorem coeff_l1_norm_rename_of_injective4 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem unit_smul_preserves_norm_and_degree {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    coeffNatAbsSum5 (u • P) = coeffNatAbsSum5 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, coeff_l1_norm_neg, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem det_coeff_l1_norm_and_degree_le {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, coeffNatAbsSum5 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    coeffNatAbsSum5 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, coeffNatAbsSum5 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(unit_smul_preserves_norm_and_degree _ _).1]
          exact (coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(unit_smul_preserves_norm_and_degree _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem sized_coordinate {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : Sized2 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (two_le_size3 L))
  · rw [sub_eq_add_neg]
    refine (coeff_l1_norm_add_le _ _).trans ?_
    rw [coeff_l1_norm_neg, coeff_l1_norm_x2, coeff_l1_norm_x2]
    exact (Nat.pow_le_pow_right (by norm_num) (two_le_size3 L)).trans' (by norm_num)

theorem sized_inv {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : Sized2 2 L y v) :
    Sized2 2 (L + 1) y v⁻¹ := by
  refine alg_of_size_iff_sized.1 (alg_of_size_mono2 ?_ (Size2.ElementaryAlgebraicSizeBounds.alg_of_size_inv y (size L) v (alg_of_size_iff_sized.2 h)))
  rw [SizedClosureReduction.size_succ_eq_mul_self]
  exact Nat.mul_le_mul_right _ (two_le_size3 L)

theorem sized_of_quotient (hS : SizedClosureProperties) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (hStage9 : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, Sized2 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : Small2 2 (size L) A) (hB : Small2 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    Sized2 2 (L + 2 * endpointCutWeight a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs hStage9 le_rfl hι hw
  have hu := law.1 A hA
  have hWitness := sized_inv (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, Sized2 2 (L + endpointCutWeight a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact SizedClosureReduction.sized_mono (by norm_num) (by omega) hu
    · exact hWitness
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have hJoint5 := hS a 2 (L + endpointCutWeight a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have hOff2 : Small2 2 (size (L + endpointCutWeight a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact two_le_size3 _
    · refine (coeff_l1_norm_mul_le _ _).trans ?_
      rw [coeff_l1_norm_x2, coeff_l1_norm_x2]
      exact Nat.one_le_two_pow
  have h := hJoint5.1 _ hOff2
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact SizedClosureReduction.sized_mono (by norm_num) (by omega) h

end SizedElementClosure

open SizedElementClosure in
theorem sized_element_closure : EffectiveTranscendence.SizedElementClosure := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨hNonneg2, hg, hLBound⟩ := exists_model_at_tower_stage g
    have hgSpec : g ≤ size (hNonneg2 + (a + 3)) := hg.trans (size_mono10 (by omega))
    have h := sized_of_quotient hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ hNonneg2 + (a + 3))
      (le_two_pow_of_le_add_two_sq hι) (fun l => sized_of_alg_of_size_of_le hgSpec (hw l)) (sized_of_bounded_of_le hgSpec hA)
      (sized_of_bounded_of_le hgSpec hB) hB0 hx
    rw [endpointCutWeight_eq, show hNonneg2 + (a + 3) + 2 * (1000 * (a + 4)) + 1 = hNonneg2 + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact algOfSize_of_sized hLBound (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨hNonneg2, hg, hLBound⟩ := exists_model_at_tower_stage g
    have hgSpec : g ≤ size (hNonneg2 + (a + 3)) := hg.trans (size_mono10 (by omega))
    have hc := TranscendenceBoundOfLift.card_le_of_hypotheses hz hy
    have law := hS (a + 3) 2 (hNonneg2 + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (le_two_pow_of_le_add_two_sq (by nlinarith)) (fun l => sized_of_alg_of_size_of_le hgSpec (hyg l))
    have h := law.2 x (sized_of_alg_of_size_of_le hgSpec hx) hy halg
    rw [endpointCutWeight_eq, show hNonneg2 + (a + 3) + 1000 * (a + 4) = hNonneg2 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact algOfSize_of_sized hLBound (by omega) h
  ·
    intro g M hM
    obtain ⟨hNonneg2, hg, hLBound⟩ := exists_model_at_tower_stage g
    have hgSpec : g ≤ size (hNonneg2 + (a + 3)) := hg.trans (size_mono10 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := det_coeff_l1_norm_and_degree_le P fun i j => by simp only [P, Matrix.of_apply, coeff_l1_norm_x2, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (hNonneg2 + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (le_size n) (le_size n)
        _ = size (n + 1) := (SizedClosureReduction.size_succ_eq_mul_self n).symm
        _ ≤ size (hNonneg2 + (a + 3)) := size_mono10 (by omega)
    have hOff2 : Small2 2 (size (hNonneg2 + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((le_size n).trans (size_mono10 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (hNonneg2 + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact le_two_pow_of_le_add_two_sq ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (hNonneg2 + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => sized_of_alg_of_size_of_le hgSpec (hM p.1 p.2))
    have h := law.1 _ hOff2
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, endpointCutWeight_eq, show hNonneg2 + (a + 3) + 1000 * (a + 4) = hNonneg2 + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact algOfSize_of_sized hLBound (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨hNonneg2, hg, hLBound⟩ := exists_model_at_tower_stage g
    have hgSpec : g ≤ size (hNonneg2 + (a + 3)) := hg.trans (size_mono10 (by omega))
    obtain ⟨Q, hQ, hQNonneg, hQLower⟩ := SizedClosureReduction.exists_nonvanishing_pderiv_at_root hz.1 (le_refl 2) (sized_of_alg_of_size_of_le hgSpec hx)
    set S := size (hNonneg2 + (a + 3) + 1) with hS4
    have hS2 : 2 ≤ S := two_le_size3 _
    have hnS : n ≤ S := (by omega : n ≤ hNonneg2 + (a + 3) + 1).trans (le_size _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ coeffNatAbsSum5 (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using SizedClosureReduction.small_iterated_pderiv3 o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have hUAux : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := SizedClosureReduction.derivation_aeval_eq_sum_pderiv13 D (fun o : Option (Fin n) => o.elim x z) Q
    rw [hQNonneg, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [hUAux, huB]
      linear_combination -hchain
    have hw : ∀ j, Sized2 2 (hNonneg2 + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact sized_of_alg_of_size_of_le (hgSpec.trans (size_mono10 (by omega))) hx
      · exact sized_coordinate z i
      · exact sized_of_alg_of_size_of_le (hgSpec.trans (size_mono10 (by omega))) (hDz i)
    have hBs : Small2 2 (size (hNonneg2 + (a + 3) + 1 + 1)) B := by
      refine SizedClosureReduction.poly_bound_rename_of_injective2 ⟨(hR none).1.trans (size_mono10 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using SizedClosureReduction.size_pow_mul_pow_le_pow_size_succ (L := hNonneg2 + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : Small2 2 (size (hNonneg2 + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, SizedClosureReduction.size_succ_eq_mul_self (hNonneg2 + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [coeff_l1_norm_neg]
        refine (coeff_l1_norm_sum_le _ _).trans ?_
        calc ∑ i, coeffNatAbsSum5 (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (coeff_l1_norm_mul_le _ _).trans (by
                rw [coeff_l1_norm_x2, mul_one, coeff_l1_norm_rename_of_injective4 Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (hNonneg2 + (a + 3) + 1 + 1) := SizedClosureReduction.size_pow_mul_pow_le_pow_size_succ (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact le_two_pow_of_le_add_two_sq (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact hQLower
    have h := sized_of_quotient hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ hNonneg2 + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [endpointCutWeight_eq, show hNonneg2 + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = hNonneg2 + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact algOfSize_of_sized hLBound (by omega) h

end ArithmeticCore.EffectiveTranscendence
