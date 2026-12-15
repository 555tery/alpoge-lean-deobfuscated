/- Reading edition
Shows that a prescribed gap set is attainable under a scaled Laurent automorphism exactly
when the corresponding coefficient minor has invertible determinant.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def PoleOrderLt (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem PoleOrderLt.mono {N N' : ℕ} {y : R⸨X⸩} (h : PoleOrderLt N y) (hN : N ≤ N') :
    PoleOrderLt N' y := fun k hk => h k (hN.trans hk)

private theorem PoleOrderLt.coeff_eq_zero_of_add_lt_one {N : ℕ} {y : R⸨X⸩} (h : PoleOrderLt N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem exists_pole_cutoff (y : R⸨X⸩) : ∃ N, PoleOrderLt N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem pole_order_lt_of_leading_scaled_auto {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : PoleOrderLt N y) : PoleOrderLt N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeff_eq_zero_of_add_lt_one m (by omega)).1 _ (by omega)

private theorem pole_cutoff_of_scaled_auto {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : PoleOrderLt N (Φ y)) : PoleOrderLt N y := by
  intro k hk
  by_contra hNonzero
  have hy0 : y ≠ 0 := fun h => hNonzero (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero hNonzero
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.coeff_eq_zero_of_add_lt_one y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem count_nongaps_below_two_mul_genus {g : ℕ} {G : Finset ℕ} (hG : IsGapSet g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem infinite_nongaps (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem nth_nonGap_not_mem (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (infinite_nongaps G) n

private theorem nth_nongap_lt_two_mul_genus {g : ℕ} {G : Finset ℕ} (hG : IsGapSet g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nongaps_below_two_mul_genus hG]; exact a.2)

private theorem nth_nongap_eq_iff {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (infinite_nongaps G)).eq_iff.trans Fin.val_inj

private theorem exists_nth_nonGap_eq {g : ℕ} {G : Finset ℕ} (hG : IsGapSet g G) {k : ℕ} (hk : k ∉ G)
    (hkBound6 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nongaps_below_two_mul_genus hG ▸ Nat.count_strict_mono hk hkBound6⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem is_gap_set_of_standard {C : SaturatedFiltration R g} (hC : C.IsStandard) : IsGapSet g C.order_nonpos_and_gap_encard_eq :=
  ⟨hC.card, hC.range⟩

private theorem f_mem_ring4 (C : SaturatedFiltration R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem basis_coeff_one_at_nongap {C : SaturatedFiltration R g} (hC : C.IsStandard) {j : ℕ} (hj : j ∉ C.order_nonpos_and_gap_encard_eq) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.coeffSingle j hj j hj]

private theorem pole_order_lt_f_of_lt {C : SaturatedFiltration R g} (hC : C.IsStandard) {j N : ℕ} (hj : j ∉ C.order_nonpos_and_gap_encard_eq)
    (hJMem : j < N) (hN : 2 * g ≤ N) : PoleOrderLt N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.coeffSingle j hj k hk', hjk]

private theorem eq_zero_of_nongap_coeff_eq_zero {C : SaturatedFiltration R g} (hB : BasisReduction) (hC : C.IsStandard) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.order_nonpos_and_gap_encard_eq, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem low_pole_eq_sum_nongap_basis {C : SaturatedFiltration R g} (hB : BasisReduction) (hC : C.IsStandard) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : PoleOrderLt (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℤ)) • C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_nongap_coeff_eq_zero hB hC (sub_mem hx (sum_mem fun a _ =>
    Genus2.smul_mem_laurent_subalgebra _ _ (f_mem_ring4 C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hkBound6 : k < 2 * g
  · obtain ⟨b, rfl⟩ := exists_nth_nonGap_eq (is_gap_set_of_standard hC) hk hkBound6
    rw [Finset.sum_eq_single b, basis_coeff_one_at_nongap hC (nth_nonGap_not_mem _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.coeffSingle _ (nth_nonGap_not_mem _ _) _ (nth_nonGap_not_mem _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((nth_nongap_eq_iff _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at hkBound6
    rw [hxl k hkBound6, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [pole_order_lt_f_of_lt hC (nth_nonGap_not_mem _ _) (nth_nongap_lt_two_mul_genus (is_gap_set_of_standard hC) a) le_rfl k hkBound6, mul_zero]

section Reduction5

variable {C : SaturatedFiltration R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def gapMinorMatrix (C : SaturatedFiltration R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem gap_minor_det_eq_matrix_det : C.gapMinorDet Φ S = (gapMinorMatrix C Φ S).det := rfl

private theorem mapped_coeff_eq_gap_matrix_sum (hB : BasisReduction) (hC : C.IsStandard) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : PoleOrderLt (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℤ)) * gapMinorMatrix C Φ S a b := by
  conv_lhs => rw [low_pole_eq_sum_nongap_basis hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [Genus2.algEquiv_smul, HahnSeries.coeff_smul, smul_eq_mul, gapMinorMatrix, Matrix.of_apply]

private theorem mem_mapped_ring_iff {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem mapped_eq_zero_of_nongap_coeffs_zero (hB : BasisReduction) (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hS : IsGapSet g S) (hDetAux4 : IsUnit (gapMinorMatrix C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_mapped_ring_iff.1 hy
  have general_type_specialization_of_inputs : PoleOrderLt (2 * g) (Φ x) := fun k hk =>
    h k fun hSPow => by have := (hS.2 k hSPow).2; omega
  have hxl := pole_cutoff_of_scaled_auto hΦ general_type_specialization_of_inputs
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (gapMinorMatrix C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← mapped_coeff_eq_gap_matrix_sum hB hC hx hxl b]
    exact h _ (nth_nonGap_not_mem _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (gapMinorMatrix C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hDetAux4] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [low_pole_eq_sum_nongap_basis hB hC hx hxl]
  simp [hca]

private theorem exists_matching_nongap_coeffs (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hS : IsGapSet g S) (hDetAux4 : IsUnit (gapMinorMatrix C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, PoleOrderLt (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := exists_pole_cutoff z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := gapMinorMatrix C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a)), sum_mem fun a _ =>
      Genus2.smul_mem_laurent_subalgebra _ _ (mem_mapped_ring_iff.2 ⟨_, f_mem_ring4 C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hkBound6 : k < 2 * g
    · obtain ⟨b, rfl⟩ := exists_nth_nonGap_eq hS hk hkBound6
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ hDetAux4, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at hkBound6
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [pole_order_lt_of_leading_scaled_auto hΦ (pole_order_lt_f_of_lt hC (nth_nonGap_not_mem _ _) (nth_nongap_lt_two_mul_genus (is_gap_set_of_standard hC) a) le_rfl) k hkBound6,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with hjInvDef
    have hj : j ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range j h).2; omega
    have hfEq := pole_order_lt_f_of_lt hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => hfEq.coeff_eq_zero_of_add_lt_one m (by push_cast; omega)).2,
        basis_coeff_one_at_nongap hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : PoleOrderLt (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), pole_order_lt_of_leading_scaled_auto hΦ hfEq k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (Genus2.smul_mem_laurent_subalgebra _ _
      (mem_mapped_ring_iff.2 ⟨_, f_mem_ring4 C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem exists_gap_change_of_unit_det (hB : BasisReduction) (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hS : IsGapSet g S) (hDetAux4 : IsUnit (gapMinorMatrix C Φ S).det) :
    ∃ C' : SaturatedFiltration R g, C'.IsStandard ∧ C'.order_nonpos_and_gap_encard_eq = S ∧ C.EquivariantBasisChanges C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with hBDef
  have hex := exists_matching_nongap_coeffs hC hΦ hS hDetAux4
  have hZeroTerm : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => mapped_eq_zero_of_nongap_coeffs_zero hB hC hΦ hS hDetAux4 hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases hCeil : k = l
    · subst hCeil; simp
    · rw [ite_eq_right hCeil, ite_eq_right (by omega)]
  have hExpansion23 : ∀ y ∈ B, ∀ N, PoleOrderLt N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine hZeroTerm _ (sub_mem hy (sum_mem fun k _ => Genus2.smul_mem_laurent_subalgebra _ _ (hmem k)))
      fun k hk => ?_
    have hPointwise : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, hPointwise, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have hMulEq : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := exists_pole_cutoff y
    rw [hExpansion23 y hy N hN]
    exact sum_mem fun k _ => Genus2.smul_mem_laurent_subalgebra _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, hMulEq⟩
  · rw [← sub_eq_zero]
    refine hZeroTerm _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases hkReal : k = 0
    · subst hkReal; simp
    · rw [ite_eq_right hkReal, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := exists_pole_cutoff (f' i * f' j)
    rw [hExpansion23 _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem unit_det_of_gap_change (hB : BasisReduction) (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hS : IsGapSet g S) {C' : SaturatedFiltration R g} (hC' : C'.IsStandard) (hData3 : C'.order_nonpos_and_gap_encard_eq = S)
    (hiso : C.EquivariantBasisChanges C' μ Φ) : IsUnit (gapMinorMatrix C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    mem_mapped_ring_iff.1 (hiso.2 ▸ f_mem_ring4 C' _)
  choose x hx hTestMem using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.order_nonpos_and_gap_encard_eq := fun b => hData3 ▸ nth_nonGap_not_mem S b
  have hxl : ∀ b, PoleOrderLt (2 * g) (x b) := fun b => pole_cutoff_of_scaled_auto hΦ
    (hTestMem b ▸ pole_order_lt_f_of_lt hC' (hnot b) (nth_nongap_lt_two_mul_genus hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← mapped_coeff_eq_gap_matrix_sum hB hC (hx b) (hxl b) b', hTestMem b, hC'.coeffSingle _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases hbSq : b = b'
  · subst hbSq
    simp
  · have hNonzero : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => hbSq ((nth_nongap_eq_iff S).1 h).symm
    simp [hbSq, hNonzero]

end Reduction5

theorem gap_change_criterion : GapChangeFromBasisReduction := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [gap_minor_det_eq_matrix_det]
  exact ⟨exists_gap_change_of_unit_det hB hC hΦ hS, fun ⟨C', hC', hData3, hiso⟩ =>
    unit_det_of_gap_change hB hC hΦ hS hC' hData3 hiso⟩

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
