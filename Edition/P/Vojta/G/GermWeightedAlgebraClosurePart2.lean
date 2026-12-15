/- Reading edition
Shows the weighted algebraicity predicate on a germ is stable under ring operations,
determinants and inverses, and that linear systems and derivation boundaries admit
solutions with controlled level increase.
-/

module

public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates
open Fintype (card)

private def levelShift (a : ℕ) : ℕ := a + 4 + endpointCutWeight (2 * a + 4) 1

private theorem three_mul_levelShift_succ_le (a : ℕ) : 3 * levelShift a + 1 ≤ endpointCutWeight a 2 := by
  unfold levelShift endpointCutWeight
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem four_le_stepCost (a : ℕ) : 4 ≤ levelShift a := by
  unfold levelShift
  omega

private theorem size_mono2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem coeffL1Norm_units_smul_and_totalDegree {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    coeffNatAbsSum5 (u • P) = coeffNatAbsSum5 P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, coeff_l1_norm_neg, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem coeffL1Norm_X2 {ι : Type} (i : ι) : coeffNatAbsSum5 (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, coeff_l1_norm_monomial]
  rfl

private theorem det_coeffL1_totalDegree_le {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, coeffNatAbsSum5 (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    coeffNatAbsSum5 M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
  constructor
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, coeffNatAbsSum5 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(coeffL1Norm_units_smul_and_totalDegree _ _).1]
          exact (coeff_l1_norm_prod_le _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(coeffL1Norm_units_smul_and_totalDegree _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

private theorem exists_independent_spanning_family {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hSpanEq28, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hSpanEq28]

private theorem exists_maximal_nonsingular_minor {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hSpanEq28⟩ := exists_independent_spanning_family (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, hRowsIndep2, hColProperty⟩ := exists_independent_spanning_family (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card hRowsIndep2
    rw [hColProperty, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := hRowsIndep2
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hSpanEq28]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem le_rank_of_minor_ne_zero2 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have hRowsIndep2 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card hRowsIndep2, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem exists_minor_rank_le {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, hDetEq16, hSpanEq28⟩ := exists_maximal_nonsingular_minor N
  refine ⟨r, f, e, hDetEq16, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hSpanEq28 m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem exists_free_coordinates {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ Frame2 : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ Frame2, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ Frame2, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun Frame2 => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ Frame2, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨Frame2, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have hPAux2 : P Frame2 := (Finset.mem_filter.1 hF).2
  refine ⟨Frame2, hPAux2, fun x hx h0 => ?_⟩
  by_contra hNonzero
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hNonzero
  have haiAux : i ∉ Frame2 := fun h => hi (h0 i h)
  have hPi : P (insert i Frame2) := by
    intro t
    obtain ⟨w, hw, hSpanAll⟩ := hPAux2 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [hSpanAll f hf, h0 f hf]
  have := hmax (insert i Frame2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem haiAux] at this
  omega

private theorem derivation_sum_smul_apply2 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem val_eq_of_mem5 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_zero2 : 𝒢.z.val 0 = 0 := by
  rw [val_eq_of_mem5 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact val_eq_of_mem5 𝒢 (h i j)⟩

private theorem det_mem_and_det_map_val {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, hWitness⟩ := lift 𝒢 M h
  have hDetEq16 : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨hDetEq16 ▸ M'.det.2, ?_⟩
  rw [hWitness, val_eq_of_mem5 𝒢 (hDetEq16 ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext hDetEq16.symm

variable {𝒢}

private theorem locallyRealizable_lower {a X L L' : ℕ} (h : 𝒢.Admissible4 a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + endpointCutWeight a 2) :
    𝒢.Admissible4 a X L' 0 := by
  obtain ⟨hs, haLe7, hX, hH⟩ := h
  have hAtomCount2 := size_mono2 (show L' + endpointCutWeight a 0 ≤ L + endpointCutWeight a 2 by simpa [endpointCutWeight] using hL')
  exact ⟨hs, haLe7.trans hL, hX, fun H hHNonneg hOff2 =>
    hH H hHNonneg ⟨hOff2.1.trans hAtomCount2, hOff2.2.trans (Nat.pow_le_pow_right (by omega) hAtomCount2)⟩⟩

variable [CharZero F]

private theorem weighted_mono_level (hR : GermBasicProperties) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.weightedSimplex X L f) :
    𝒢.weightedSimplex X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem weighted_aeval (hR : GermBasicProperties) {a X L : ℕ} (hs : 𝒢.s ≤ a) (haLe7 : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.weightedSimplex X L (y l))
    (P : MvPolynomial ι ℤ) (hIndexWeightEq : P.totalDegree ≤ a + 2) (hCoeffLe16 : coeffNatAbsSum5 P ≤ (a + 2) ^ (a + 2)) :
    𝒢.weightedSimplex X (L + levelShift a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hUpper : Small2 X (size (L + a + 4)) P := by
    refine ⟨hIndexWeightEq.trans ((Nat.le_mul_self _).trans hN), hCoeffLe16.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => weighted_mono_level hR hX (by omega) (hy l)) hUpper
  have he : L + levelShift a = L + a + 4 + endpointCutWeight (2 * a + 4) 1 := by unfold levelShift; ring
  rwa [he]

private theorem weightedSimplex_zero (hR : GermBasicProperties) {a X L : ℕ} (hs : 𝒢.s ≤ a) (haLe7 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.weightedSimplex X (L + levelShift a) 0 := by
  simpa using weighted_aeval hR hs haLe7 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [coeff_l1_norm_zero])

private theorem weighted_one (hR : GermBasicProperties) {a X L : ℕ} (hs : 𝒢.s ≤ a) (haLe7 : a ≤ L) (hX : 2 ≤ X) :
    𝒢.weightedSimplex X (L + levelShift a) 1 := by
  simpa using weighted_aeval hR hs haLe7 hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [coeff_l1_norm_one]; exact Nat.one_le_pow _ _ (by omega))

private theorem weighted_mul (hR : GermBasicProperties) {a X L : ℕ} (hs : 𝒢.s ≤ a) (haLe7 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.weightedSimplex X L f) (hg : 𝒢.weightedSimplex X L g) : 𝒢.weightedSimplex X (L + levelShift a) (f * g) := by
  have h := weighted_aeval hR hs haLe7 hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (coeff_l1_norm_mul_le _ _).trans ?_
    rw [coeffL1Norm_X2, coeffL1Norm_X2]
    exact Nat.one_le_pow _ _ (by omega)

private theorem weighted_det (hR : GermBasicProperties) {a X L : ℕ} (hs : 𝒢.s ≤ a) (haLe7 : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.weightedSimplex X L (M i j)) :
    𝒢.weightedSimplex X (L + levelShift a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := det_coeffL1_totalDegree_le P fun i j => by
    simp only [P, Matrix.of_apply, coeffL1Norm_X2, totalDegree_X, le_refl, and_self]
  have h := weighted_aeval hR hs haLe7 hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc coeffNatAbsSum5 P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem weighted_inv (hR : GermBasicProperties) {a X L L' : ℕ} (h : 𝒢.Admissible4 a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + endpointCutWeight a 2) {f : 𝒢.K} (hf : 𝒢.weightedSimplex X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.weightedSimplex X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (locallyRealizable_lower h hL hL') hf

private theorem rank_map_val_eq (hR : GermBasicProperties) {a X L : ℕ} (hr : 𝒢.Admissible4 a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.weightedSimplex X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, haLe7, hX, _⟩ := hr
  have hb := three_mul_levelShift_succ_le a
  have hAux : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e hRVal
    refine ⟨(det_mem_and_det_map_val 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (weighted_inv hR hr (Nat.le_add_right L (levelShift a)) (by omega)
      (weighted_det hR hs haLe7 hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := exists_minor_rank_le M
  obtain ⟨r', f', e', hFirst, h2'⟩ := exists_minor_rank_le (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (le_rank_of_minor_ne_zero2 M f e h1).trans (rank_le_card_width M)
  have hrAux5 : r' ≤ card ν := (le_rank_of_minor_ne_zero2 _ f' e' hFirst).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (le_rank_of_minor_ne_zero2 M f' e' fun h0 => hFirst ?_)
    rw [(hAux r' f' e' hrAux5).1, h0, val_zero2]
  · exact h2.trans (le_rank_of_minor_ne_zero2 _ f e (by rw [(hAux r f e hr1).1]; exact (hAux r f e hr1).2 h1))

private theorem weightedSimplex_det_and_inv (hR : GermBasicProperties) {a X L : ℕ} (hr : 𝒢.Admissible4 a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.weightedSimplex X L (M i j)) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 2) M.det ∧ (∀ i j, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, haLe7, hX, _⟩ := hr
  have hb := three_mul_levelShift_succ_le a
  have h4 := four_le_stepCost a
  have hDetEq16 := weighted_det hR hs haLe7 hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have hMulAux := (det_mem_and_det_map_val 𝒢 M hA).2
  have hWeighted7 : ∀ i j, 𝒢.weightedSimplex X (L + 3 * levelShift a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact weighted_mono_level hR hX (by omega) (weightedSimplex_zero hR hs haLe7 hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (weighted_inv hR hr (Nat.le_add_right L (levelShift a)) (by omega) hDetEq16).2
      have hadj : 𝒢.weightedSimplex X (L + levelShift a + levelShift a) (M.updateRow j (Pi.single i 1)).det := by
        refine weighted_det hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [weighted_one hR hs haLe7 hX, weightedSimplex_zero hR hs haLe7 hX]
        · exact weighted_mono_level hR hX (by omega) (hM _ _)
      have := weighted_mul hR hs (by omega) hX (weighted_mono_level hR hX (by omega) hi) hadj
      exact weighted_mono_level hR hX (by omega) this
  refine ⟨weighted_mono_level hR hX (by omega) hDetEq16, fun i j => weighted_mono_level hR hX (by omega) (hWeighted7 i j), ?_⟩
  by_cases hd : M.det = 0
  · have hDetAux8 : (M.map 𝒢.z.val).det = 0 := by rw [hMulAux, hd, val_zero2]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [hDetAux8]; exact not_isUnit_zero)]
    ext i j
    simp [val_zero2]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', hvAux5⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', hV5⟩ := lift 𝒢 M⁻¹ fun i j => (hWeighted7 i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [hvAux5, hV5, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem derivation_eq_zero_of_T (hR : GermBasicProperties) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem sum_smul_D_apply_T (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [derivation_sum_smul_apply2]
  simp [𝒢.dual]

private theorem coeffs_eq_zero_of_linearIndependent (hR : GermBasicProperties) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hWitness : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := derivation_eq_zero_of_T hR _ fun i => by rw [derivation_sum_smul_apply2]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 hWitness c h0 b

private theorem card_le_of_linearIndependent_derivations (hR : GermBasicProperties) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hWitness : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let RationalPeriodMap : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (RationalPeriodMap ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := coeffs_eq_zero_of_linearIndependent hR v hWitness c fun i => by
      have := congrFun hc i
      simpa [RationalPeriodMap, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem exists_weighted_solution (hR : GermBasicProperties) {a X L L₁ : ℕ} (hr : 𝒢.Admissible4 a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * levelShift a + 1 ≤ L + endpointCutWeight a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.weightedSimplex X L₁ (A m j)) (hb : ∀ m, 𝒢.weightedSimplex X L₁ (b m))
    (hSolvable3 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.weightedSimplex X (L₁ + 2 * levelShift a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, haLe7, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := hSolvable3
  obtain ⟨r, f, e, hDetEq16, hSpanEq28⟩ := exists_maximal_nonsingular_minor A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hIndexRelation
    by_contra hNonzero
    exact hDetEq16 (Matrix.det_zero_of_column_eq hNonzero fun i => by simp [M, hIndexRelation])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have hAction4 : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hDetEq16]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hCramer : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hCramer]
      have hd := weighted_det hR hs (haLe7.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (weighted_inv hR hr (by omega) (by omega) hd).2
      have hn := weighted_det hR hs (haLe7.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := weighted_mul hR hs (by omega) hX hi (weighted_mono_level hR hX (by omega) hn)
      exact weighted_mono_level hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact weighted_mono_level hR hX (by omega) (weightedSimplex_zero hR hs (haLe7.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hSpanEq28 m)
    have hLin2 : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hLin2, ← hc', hLin2]
    simp only [hAction4, hc']

private theorem exists_boundary_extension (hR : GermBasicProperties) {a X L : ℕ} (hr : 𝒢.Admissible4 a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (hFamily32 : 𝒢.GridBoundary X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.weightedSimplex X L (A m i)) (hKernel13 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.GridBoundary X (L + endpointCutWeight a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, haLe7, hX, _⟩ := hr
  have hb := three_mul_levelShift_succ_le a
  obtain ⟨Frame2, hsurj, hinj⟩ := exists_free_coordinates A
  have hw : ∀ f : Frame2, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.weightedSimplex X (L + levelShift a + 2 * levelShift a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : Frame2, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.weightedSimplex X (L + levelShift a) 0 := weightedSimplex_zero hR hs haLe7 hX
    have h1 : 𝒢.weightedSimplex X (L + levelShift a) 1 := weighted_one hR hs haLe7 hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, hcEq5⟩ := exists_weighted_solution hR hr (L₁ := L + levelShift a) (by omega) (by omega) (μ := μ ⊕ Frame2)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [weighted_mono_level hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using hcEq5 (.inl m), fun f' => by simpa using hcEq5 (.inr f')⟩
  choose w hwAlg hDeriv31 hSpanAll using hw
  let U : Frame2 → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => sum_smul_D_apply_T (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have hSubsetQ : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => hKernel13 m b
    · exact fun m => by simp only [hUT]; exact hDeriv31 f m
  have hSizeAll4 : ∀ d ∈ t₀, ∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact weighted_mono_level hR hX (by omega) (hFamily32.2 b i)
    · rw [hUT]
      exact weighted_mono_level hR hX (by omega) (hwAlg f i)
  have hInjective16 : Function.Injective v := hFamily32.1.injective
  obtain ⟨B, hBt, hsB, hSumLe2, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff hInjective16).2 hFamily32.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have hInjU : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have hInjective : Function.Injective (Sum.elim v u) :=
    hInjective16.sumElim hInjU (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff hInjective).1 (by rw [hrange]; exact hB)
  have hSpanEq28 : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 hSumLe2)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => hSizeAll4 _ (hmem b) i⟩, fun d => ?_⟩
  rw [hSpanEq28]
  refine ⟨fun hd => Submodule.span_le.2 hSubsetQ hd, fun hd => ?_⟩
  · have hExp : d = ∑ f : Frame2, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : Frame2, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact derivation_eq_zero_of_T hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, derivation_sum_smul_apply2, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hDeriv31 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : Frame2 => hSpanAll f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [hExp]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem germ_regularity_assembly : GermMatrixReduction := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, haLe7, hX, _⟩ := hr
  have hb := three_mul_levelShift_succ_le a
  refine ⟨fun μ ν _ _ M hν hM => Germ.rank_map_val_eq hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.weightedSimplex_det_and_inv hR hr M hμ hM, fun κ _ v hWitness => ?_⟩
  have hκ := Germ.card_le_of_linearIndependent_derivations hR v hWitness.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA hKernel13 => Germ.exists_boundary_extension hR hr v hWitness μ A hA hKernel13⟩
  obtain ⟨c', hc', heq⟩ := Germ.exists_weighted_solution hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => hWitness.2 b i) hc
    ⟨c, fun i => by rw [derivation_sum_smul_apply2]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.coeffs_eq_zero_of_linearIndependent hR v hWitness.1 _ fun i => by
    have h := heq i
    rw [derivation_sum_smul_apply2] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.weighted_mono_level hR hX (by omega) (hc' b)

end ArithmeticCore.V.AtlasAssembly
