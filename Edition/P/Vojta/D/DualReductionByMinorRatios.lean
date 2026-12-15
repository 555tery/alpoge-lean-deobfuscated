/- Reading edition
Uses independent matrix rows to select an invertible minor, expresses solution coordinates
as determinant ratios, and bounds their logarithmic heights for a dual reduction.
-/

module
public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

private lemma small_mono_right3 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : Small2 X b P) : Small2 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma size_mono3 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma endpointCutWeight_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma third_add_second_weight_le_fifth (a : ℕ) : endpointCutWeight a 3 + endpointCutWeight a 2 ≤ endpointCutWeight a 5 := by
  unfold endpointCutWeight
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma locallyRealizable_mono5 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (ha : a ≤ L') (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) : 𝒢.Admissible4 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (small_mono_right3 (by have := h.2.2.1; omega) (size_mono3 hle) hS)⟩

private lemma val_zero2 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [ArithmeticCore.V.RationalPoint2.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma val_one2 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [ArithmeticCore.V.RationalPoint2.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma dot_product_zero_of_mem_span {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def sumByColumn {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma dot_product_sum_by_column {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ sumByColumn col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, sumByColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma sum_by_column_apply_of_injective {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : sumByColumn col x (col t) = x t := by
  unfold sumByColumn
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma sum_by_column_eq_zero_off_range {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : sumByColumn col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma sum_by_column_comp_eq_of_support {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    sumByColumn col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact sum_by_column_apply_of_injective hcol _ t
  · rw [sum_by_column_eq_zero_off_range col _ hl, hz l hl]

private lemma exists_injective_submatrix_det_ne_zero {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, hSpan, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, hSpan, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have hLinIndep : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hLinIndep)).ne_zero

private lemma solution_eq_neg_minor_ratio {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (coeffs20 : Fin m → k)
    (hc : B.submatrix id I *ᵥ coeffs20 = -fun r => B r l₀) (hDetNe50 : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    coeffs20 i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ coeffs20) = (B.submatrix id I).det • coeffs20 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma log_height_neg_minor_ratio_le {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ maximalMinorLogHeight B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem assemble_dual_reduction2 : StableSpanRelationAssembly := by
  intro hWeight hHoms hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 hjLt hF hΨ hH heq hSpanLtTop
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have hALeL : a ≤ L := hR.2.1
  have hc : L + endpointCutWeight a 3 + endpointCutWeight a 2 ≤ L + endpointCutWeight a 5 := by have := third_add_second_weight_le_fifth a; omega
  have hLevelFour : 𝒢.Admissible4 a X L 4 :=
    locallyRealizable_mono5 hR hALeL (by have := endpointCutWeight_mono a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.Admissible4 a X (L + endpointCutWeight a 3) 2 := locallyRealizable_mono5 hR (by omega) hc
  obtain ⟨hEntryBound, m, ℓ, hlen, hSpanK, hind, hSpanQ⟩ := hIB 𝒢 a X L j κ ν v Ψ hLevelFour hν hjLt.le hF hΨ
  obtain ⟨hSimplexAux, hHomsSpec, -⟩ := hHoms ℚ 𝒢 a X (L + endpointCutWeight a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.weightedSimplex X L' f → 𝒢.weightedSimplex X L'' f :=
    fun {L' L''} f h1 h2 => (hWeight ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have hEmpty := (hWeight ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have hZeroMem : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) 0 := by
    simpa using hEmpty 0 hR.1 hALeL hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [coeffNatAbsSum5]⟩
  have hOneMem : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) 1 := by
    simpa using hEmpty 1 hR.1 hALeL hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [coeffNatAbsSum5] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + endpointCutWeight a 1 ≤ L + endpointCutWeight a 3 := by have := endpointCutWeight_mono a (show 1 ≤ 3 by norm_num); omega
  have hShiftLe : L + endpointCutWeight a 1 ≤ L + endpointCutWeight a 5 := by have := endpointCutWeight_mono a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => iteratedDeriv2 v (ℓ i) (Ψ l)
  have hREntries : ∀ i l, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (R i l) := fun i l => hEntryBound (ℓ i) (hlen i).le l
  let rQ : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have hRowSpanRat : Submodule.span ℚ (Set.range rQ.row) = 𝒢.specializedDerivativeSpan v Ψ j := hSpanQ
  have hRowIndependent : LinearIndependent ℚ rQ.row := hind
  have hFinrank : Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ j) = m := by
    rw [← hRowSpanRat, finrank_span_eq_card hRowIndependent, Fintype.card_fin]
  have hSpanR : Submodule.span 𝒢.K (Set.range R.row) = derivativeSpan v Ψ j := hSpanK
  obtain ⟨m', B, hBIndep, hSpanEq, hHeight2⟩ := hH
  obtain rfl : m = m' := by rw [← hFinrank, ← hSpanEq, finrank_span_eq_card hBIndep, Fintype.card_fin]
  obtain ⟨I, hIndepI, hISpec⟩ := exists_injective_submatrix_det_ne_zero B hBIndep
  have hMLtCard : m < card ν := by
    have := Submodule.finrank_lt hSpanLtTop
    rwa [hFinrank, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (hIndepI e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have hMSome : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have hMNone : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have hMEntries : ∀ r t, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (M r t) := by
    rintro (_ | k) t
    · rw [hMNone]
      split_ifs
      · exact hmono _ h13 hOneMem
      · exact hmono _ h13 hZeroMem
    · exact hREntries k (col t)
  have hCardLe : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, hMatrixBound3, hMatrixAux7⟩ := hHomsSpec (Option (Fin m)) M hCardLe hMEntries
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have hNSome : ∀ k t, N (some k) t = rQ k (col t) := fun _ _ => rfl
  have hNNone : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [hMNone]
    split_ifs
    · exact val_one2 𝒢
    · exact val_zero2 𝒢
  have hKerSub : ∀ x : ν → ℚ, (∀ k, rQ k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine dot_product_zero_of_mem_span (u := rQ.row) hx ?_
    rw [hRowSpanRat, ← hSpanEq]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hISpec))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, hNNone] using this
      have hsome : ∀ k, ∑ i, rQ k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, hNSome, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ sumByColumn I (fun i => x (some i)) = 0 :=
        hKerSub _ fun k => by rw [dot_product_sum_by_column]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [dot_product_sum_by_column] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have hDetUnit : IsUnit M.det := by
    by_contra hDetNe50
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M hDetNe50
    have h1 : N⁻¹ = 0 := by
      rw [← hMatrixAux7, h0]
      ext r t
      simp [val_zero2]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have hMulInv : M * M⁻¹ = 1 := mul_nonsing_inv M hDetUnit
  let y : ν → 𝒢.K := sumByColumn col fun t => M⁻¹ t none
  let c : ν → ℚ := sumByColumn col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, sum_by_column_apply_of_injective hcol]
      rw [← hMatrixAux7]
      rfl
    · simp only [y, c, sum_by_column_eq_zero_off_range col _ hl, val_zero2]
  have hRy : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [dot_product_sum_by_column]
    have := congr_fun (congr_fun hMulInv (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun hMulInv none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [hMNone, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (sum_by_column_apply_of_injective hcol _ none).trans this
  have hDotZero : ∀ k, rQ k ⬝ᵥ c = 0 := by
    intro k
    rw [dot_product_sum_by_column]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [hNNone, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (sum_by_column_apply_of_injective hcol _ none).trans this
  have hPsiMem : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [hSpanR]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := dot_product_zero_of_mem_span (u := R.row) hRy hPsiMem
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have hSSimplex : ∀ r l, 𝒢.weightedSimplex X (L + endpointCutWeight a 3) (S r l) := by
      rintro (_ | k') l
      · exact hEntryBound (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact hREntries k' l
    have hSpanS : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.specializedDerivativeSpan v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← hRowSpanRat]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← hRowSpanRat]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hSimplexAux _ _ S hν hSSimplex, rank_eq_finrank_span_row, hSpanS, hFinrank]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hSimplexAux _ _ R hν hREntries, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card hRowIndependent).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have hvyZero : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have hzOffRange : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, sum_by_column_eq_zero_off_range col _ hl, map_zero]
    have hZBaseZero : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have hRz : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := dot_product_zero_of_mem_span hRy (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [hRy k, map_zero]
      have hSumZero : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - hSumZero
    have hZColZero : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hDetUnit)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, hMNone, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact hZBaseZero
      · have := hRz k
        rw [← sum_by_column_comp_eq_of_support hcol z hzOffRange, dot_product_sum_by_column] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun hZColZero t
    · exact hzOffRange l hl
  have hyEntries : ∀ l, 𝒢.weightedSimplex X (L + endpointCutWeight a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from sum_by_column_apply_of_injective hcol _ t]
      exact hmono _ hc (hMatrixBound3 t none)
    · rw [show y l = 0 from sum_by_column_eq_zero_off_range col _ hl]
      exact hmono _ hShiftLe hZeroMem
  have hHNonneg : 0 ≤ h := (logHeight_nonneg _).trans hHeight2
  have hSubmatrixMul : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := hKerSub c hDotZero r
    rw [← sum_by_column_comp_eq_of_support hcol c (fun l hl => sum_by_column_eq_zero_off_range col _ hl), dot_product_sum_by_column,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have hLogHeightY : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact hHNonneg
      · change logHeight₁ (c (I i)) ≤ h
        rw [solution_eq_neg_minor_ratio B I l₀ _ hSubmatrixMul hISpec i]
        exact (log_height_neg_minor_ratio_le B I _).trans hHeight2
    · rw [show c l = 0 from sum_by_column_eq_zero_off_range col _ hl, logHeight₁_zero]
      exact hHNonneg
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨hyEntries l, hLogHeightY l, fun i => hvyZero i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end ArithmeticCore.V.AtlasAssembly
