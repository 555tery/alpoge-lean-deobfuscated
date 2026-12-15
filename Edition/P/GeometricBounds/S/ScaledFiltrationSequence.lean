/- Reading edition
Defines rescaling a filtration by unit powers and a coefficient-scaling automorphism,
proving it preserves standardness, admissibility, generation and binary values while
transforming coefficients, derivatives and partner terms predictably.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.ScaledSequence
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def scaleFiltration (C : SaturatedFiltration R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : SaturatedFiltration R g :=
  ⟨C.order_nonpos_and_gap_encard_eq, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : SaturatedFiltration R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem coe_zpow_mul_coe_zpow (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem scaled_seq_basis_coeff (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((scaleFiltration C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [scaleFiltration, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, coe_zpow_mul_coe_zpow]

theorem scale_constraints_scaled_seq (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.IsWeightedScaling μ (scaleFiltration C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [SaturatedFiltration.c, scaled_seq_basis_coeff hcoeff, add_sub_cancel]

private theorem finite_support_nonpositive_coeff_mul (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem scaled_seq_is_standard (hC : C.IsStandard) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (scaleFiltration C μ Φ).IsStandard := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (scaleFiltration C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (scaleFiltration C μ Φ).f l := by
        simp only [scaleFiltration, smul_smul, coe_zpow_mul_coe_zpow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [algEquiv_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [scaleFiltration, hC.one]
  · simp [scaleFiltration, hC.zero j hj]
  · rw [scaled_seq_basis_coeff hcoeff, hC.coeffSingle j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (scaleFiltration C μ Φ).f i * (scaleFiltration C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [scaleFiltration, map_mul, smul_eq_algebraMap_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem ring_map_eq_scaled_seq_ring : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (scaleFiltration C μ Φ).ring := by
  rw [SaturatedFiltration.ring, AlgHom.map_adjoin, SaturatedFiltration.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (scaleFiltration C μ Φ).f l := by
      simp only [scaleFiltration, smul_smul, coe_zpow_mul_coe_zpow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact smul_mem_laurent_subalgebra _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact smul_mem_laurent_subalgebra _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem scaled_seq_is_admissible_zeta (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.IsAdmissibleZeta) :
    (scaleFiltration C μ Φ).IsAdmissibleZeta := by
  intro j w hw
  rw [(scale_constraints_scaled_seq hcoeff).2, h j w hw, mul_zero]

theorem map_single_one_eq_zpow_smul (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem scaled_seq_matched_generated (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.MatchedGenerated) :
    (scaleFiltration C μ Φ).MatchedGenerated := by
  refine ⟨?_, fun k hk hkLeG2 => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, map_single_one_eq_zpow_smul hcoeff, smul_smul, coe_zpow_mul_coe_zpow]
    simp
  · change ((scaleFiltration C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [scaled_seq_basis_coeff hcoeff, h.2 k hk hkLeG2, mul_zero]

theorem derivative_scaled_auto (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem partner_scaled_seq (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (scaleFiltration C μ Φ).partner_orientation_spec i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.partner_orientation_spec i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((scaleFiltration C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, scaled_seq_basis_coeff hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [coe_zpow_mul_coe_zpow, coe_zpow_mul_coe_zpow]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold SaturatedFiltration.partner_orientation_spec
  rw [finsum_congr key, ← mul_finsum' _ _ (finite_support_nonpositive_coeff_mul Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, coe_zpow_mul_coe_zpow, ← sub_eq_add_neg]
  ring

theorem wronskian_term_scaled (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (scaleFiltration C μ Φ).f h' * LaurentSeries.derivative R ((scaleFiltration C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [map_single_one_eq_zpow_smul hcoeff, smul_smul, coe_zpow_mul_coe_zpow, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [scaleFiltration, map_smul, derivative_scaled_auto hcoeff, map_mul]
  simp only [smul_eq_algebraMap_mul, map_mul]
  ring

theorem scaled_seq_binary_values (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (scaleFiltration C μ Φ).base_scale_input = C.base_scale_input := by
  unfold SaturatedFiltration.base_scale_input
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.order_nonpos_and_gap_encard_eq} => C.partner_orientation_spec C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.order_nonpos_and_gap_encard_eq} => (scaleFiltration C μ Φ).partner_orientation_spec
      (scaleFiltration C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (scaleFiltration C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((scaleFiltration C μ Φ).f ((scaleFiltration C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (scaleFiltration C μ Φ).top = C.top from rfl]
    rw [wronskian_term_scaled hcoeff, partner_scaled_seq hcoeff, ← mul_assoc, coe_zpow_mul_coe_zpow, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.order_nonpos_and_gap_encard_eq} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [coe_zpow_mul_coe_zpow, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem exists_standard_scaled_filtration (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : SaturatedFiltration R g, C'.IsStandard ∧ C.IsWeightedScaling μ C' ∧ C.EquivariantBasisChanges C' μ Φ ∧ C'.base_scale_input = C.base_scale_input ∧ (C.MatchedGenerated → C'.MatchedGenerated) ∧
      (C.IsAdmissibleZeta → C'.IsAdmissibleZeta) :=
  ⟨scaleFiltration C μ Φ, scaled_seq_is_standard hC hcoeff, scale_constraints_scaled_seq hcoeff, ⟨hΦ, ring_map_eq_scaled_seq_ring⟩, scaled_seq_binary_values hcoeff,
    scaled_seq_matched_generated hcoeff, scaled_seq_is_admissible_zeta hcoeff⟩

end ArithmeticCore.MilnorWood2.Genus2.ScaledSequence
