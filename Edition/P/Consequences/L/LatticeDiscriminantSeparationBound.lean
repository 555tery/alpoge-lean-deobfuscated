/- Reading edition
Bounds the lattice discriminant norm by a universal constant times ρ⁻¹² by assigning
separated lattice points to distinct integer grid cells.
-/

module
public import P.Consequences.E.EllipticGaloisImageBoundStatements
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

namespace ArithmeticResults

private noncomputable def complexGridCell (ρ : ℝ) (z : ℂ) : Fin 2 → ℤ :=
  ![⌊2 * z.re / ρ⌋, ⌊2 * z.im / ρ⌋]

private lemma dist_lt_of_grid_cell_eq {ρ : ℝ} (hρ : 0 < ρ) {z w : ℂ}
    (h : complexGridCell ρ z = complexGridCell ρ w) : ‖z - w‖ < ρ := by
  have hTailBound := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h 0)
  have hMapAux4 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h 1)
  rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hρ, div_lt_one hρ] at hTailBound hMapAux4
  calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < ρ := by simp only [Complex.sub_re, Complex.sub_im]; norm_num at hTailBound hMapAux4; linarith

private lemma abs_floor_le_abs_add_one (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, le_abs_self x, neg_abs_le x]

private lemma scaled_grid_cell_norm_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ρ * ‖complexGridCell ρ z‖ ≤ 2 * ‖z‖ + ρ := by
  rw [← le_div_iff₀' hρ, pi_norm_le_iff_of_nonneg (by positivity)]
  have key (x : ℝ) (hx : |x| ≤ ‖z‖) : ‖⌊2 * x / ρ⌋‖ ≤ (2 * ‖z‖ + ρ) / ρ := by
    rw [Int.norm_eq_abs, add_div, div_self hρ.ne']
    refine (abs_floor_le_abs_add_one _).trans ?_
    rw [abs_div, abs_mul, abs_two, abs_of_pos hρ]
    gcongr
  intro i
  fin_cases i
  · exact key _ (Complex.abs_re_le_norm z)
  · exact key _ (Complex.abs_im_le_norm z)

private lemma summable_integer_pair_inv_norm_pow {k : ℕ} (hk : 3 ≤ k) :
    Summable fun n : Fin 2 → ℤ ↦ (‖n‖ ^ k)⁻¹ := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast hk
  refine (EisensteinSeries.summable_one_div_norm_rpow hk').congr fun n ↦ ?_
  rw [Real.rpow_neg (norm_nonneg n), Real.rpow_natCast]

private lemma lattice_eisenstein_norm_le (L : PeriodPair) {ρ : ℝ} (hρ : 0 < ρ)
    (hL : ∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) {k : ℕ} (hk : 3 ≤ k) :
    ‖L.G k‖ ≤ (3 / ρ) ^ k * ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ := by
  set e : L.lattice → Fin 2 → ℤ := fun l ↦ complexGridCell ρ l
  have he : Function.Injective e := by
    intro l l' h
    by_contra hNonzero
    have hmem : (l : ℂ) - l' ∈ L.lattice := sub_mem l.2 l'.2
    have hne' : (l : ℂ) - l' ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne hNonzero)
    exact (hL _ hmem hne').not_gt (dist_lt_of_grid_cell_eq hρ h)
  have he0 : e 0 = 0 := by ext i; fin_cases i <;> simp [e, complexGridCell]
  have hg := summable_integer_pair_inv_norm_pow hk
  have hPointwise (l : L.lattice) : (‖(l : ℂ)‖ ^ k)⁻¹ ≤ (3 / ρ) ^ k * (‖e l‖ ^ k)⁻¹ := by
    rcases eq_or_ne l 0 with rfl | hl
    · rw [ZeroMemClass.coe_zero, norm_zero, zero_pow (by omega), inv_zero]
      positivity
    have hl' : (l : ℂ) ≠ 0 := by simpa using hl
    have hLogAux15 := hL _ l.2 hl'
    have hn : 0 < ‖e l‖ := norm_pos_iff.mpr fun h ↦ hl (he (h.trans he0.symm))
    have hle : ρ * ‖e l‖ / 3 ≤ ‖(l : ℂ)‖ := by
      linarith [scaled_grid_cell_norm_le hρ (l : ℂ)]
    calc (‖(l : ℂ)‖ ^ k)⁻¹ ≤ ((ρ * ‖e l‖ / 3) ^ k)⁻¹ := by gcongr
      _ = (3 / ρ) ^ k * (‖e l‖ ^ k)⁻¹ := by
        rw [← inv_pow, ← inv_pow, ← mul_pow]
        congr 1
        field_simp
  have hf : Summable fun l : L.lattice ↦ (‖(l : ℂ)‖ ^ k)⁻¹ :=
    .of_nonneg_of_le (fun _ ↦ by positivity) hPointwise ((hg.comp_injective he).mul_left _)
  calc ‖L.G k‖ ≤ ∑' l : L.lattice, ‖((l : ℂ) ^ k)⁻¹‖ :=
        norm_tsum_le_tsum_norm (by simpa using hf)
    _ = ∑' l : L.lattice, (‖(l : ℂ)‖ ^ k)⁻¹ := by simp
    _ ≤ ∑' n, (3 / ρ) ^ k * (‖n‖ ^ k)⁻¹ :=
        hf.tsum_le_tsum_of_inj e he (fun _ _ ↦ by positivity) hPointwise (hg.mul_left _)
    _ = (3 / ρ) ^ k * ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ := tsum_mul_left

public theorem lattice_discriminant_norm_bound : LatticeDiscriminantNormBound := by
  set S : ℕ → ℝ := fun k ↦ ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹
  refine ⟨3 ^ 12 * (60 ^ 3 * S 4 ^ 3 + 27 * 140 ^ 2 * S 6 ^ 2), fun L ρ hρ hL ↦ ?_⟩
  have h4 := lattice_eisenstein_norm_le L hρ hL (k := 4) (by norm_num)
  have h6 := lattice_eisenstein_norm_le L hρ hL (k := 6) (by norm_num)
  calc ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ ‖L.g₂‖ ^ 3 + 27 * ‖L.g₃‖ ^ 2 := by
        refine (norm_sub_le _ _).trans_eq ?_
        simp [norm_pow]
    _ = (60 * ‖L.G 4‖) ^ 3 + 27 * (140 * ‖L.G 6‖) ^ 2 := by
        simp [PeriodPair.g₂, PeriodPair.g₃]
    _ ≤ (60 * ((3 / ρ) ^ 4 * S 4)) ^ 3 + 27 * (140 * ((3 / ρ) ^ 6 * S 6)) ^ 2 := by
        gcongr
    _ = 3 ^ 12 * (60 ^ 3 * S 4 ^ 3 + 27 * 140 ^ 2 * S 6 ^ 2) / ρ ^ 12 := by
        field_simp

end ArithmeticResults
