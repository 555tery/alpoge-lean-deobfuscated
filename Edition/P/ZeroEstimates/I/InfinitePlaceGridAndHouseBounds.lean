/- Reading edition
Discretizes number field embeddings into grid cells, bounds the house of differences
within each cell and counts the possible cells in a bounded grid.
-/

module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

namespace ZeroEstimates

open NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

noncomputable def infinitePlaceGridIndex (s : ℝ) (α : K) : InfinitePlace K → ℤ × ℤ :=
  fun w => (⌊(w.embedding α).re / s⌋, ⌊(w.embedding α).im / s⌋)

open scoped Classical in
noncomputable def layerBand (N : ℕ) : Finset (InfinitePlace K → ℤ × ℤ) :=
  Fintype.piFinset fun w => if w.IsReal then Finset.Icc (-(N : ℤ)) N ×ˢ {0}
    else Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem house_le_iff_forall_embedding_norm_le {α : K} {r : ℝ} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

theorem abs_sub_lt_of_floor_div_eq2 {s a b : ℝ} (hs : 0 < s) (h : ⌊a / s⌋ = ⌊b / s⌋) :
    |a - b| < s := by
  have h1 := Int.floor_le (a / s)
  have h2 := Int.lt_floor_add_one (a / s)
  have h3 := Int.floor_le (b / s)
  have h4 := Int.lt_floor_add_one (b / s)
  rw [h] at h1 h2
  have h5 : |a / s - b / s| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rwa [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h5

theorem house_sub_le_of_grid_index_eq {s : ℝ} (hs : 0 < s) {α β : K}
    (h : infinitePlaceGridIndex s α = infinitePlaceGridIndex s β) : house (α - β) ≤ 2 * s := by
  rw [house_le_iff_forall_embedding_norm_le (by linarith)]
  intro φ
  have hw := congrFun h (InfinitePlace.mk φ)
  simp only [infinitePlaceGridIndex, Prod.mk.injEq] at hw
  have hReLe := abs_sub_lt_of_floor_div_eq2 hs hw.1
  have hImLe3 := abs_sub_lt_of_floor_div_eq2 hs hw.2
  have key : ‖φ (α - β)‖ = ‖(InfinitePlace.mk φ).embedding (α - β)‖ := by
    rcases InfinitePlace.embedding_mk_eq φ with h' | h'
    · rw [h']
    · rw [h', ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj]
  rw [key, map_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  linarith

theorem grid_index_mem_layer_band {s R : ℝ} (hs : 0 < s) {α : K} (hα : house α ≤ R) :
    infinitePlaceGridIndex s α ∈ layerBand ⌈R / s⌉₊ := by
  classical
  have hR : 0 ≤ R := (house_nonneg α).trans hα
  have hN : R / s ≤ (⌈R / s⌉₊ : ℝ) := Nat.le_ceil _
  have hbound : ∀ t : ℝ, |t| ≤ R →
      ⌊t / s⌋ ∈ Finset.Icc (-(⌈R / s⌉₊ : ℤ)) (⌈R / s⌉₊ : ℤ) := by
    intro t ht
    rw [abs_le] at ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      rw [le_div_iff₀ hs]
      nlinarith [div_mul_cancel₀ R hs.ne']
    · have h1 : (⌊t / s⌋ : ℝ) ≤ t / s := Int.floor_le _
      have h2 : t / s ≤ R / s := div_le_div_of_nonneg_right ht.2 hs.le
      exact_mod_cast h1.trans (h2.trans hN)
  simp only [layerBand, Fintype.mem_piFinset]
  intro w
  have hb : ‖w.embedding α‖ ≤ R := (house_le_iff_forall_embedding_norm_le hR).1 hα _
  have hReLe : |(w.embedding α).re| ≤ R := (Complex.abs_re_le_norm _).trans hb
  have hImLe3 : |(w.embedding α).im| ≤ R := (Complex.abs_im_le_norm _).trans hb
  split_ifs with hw
  · rw [Finset.mem_product]
    refine ⟨hbound _ hReLe, ?_⟩
    have h0 : (w.embedding α).im = 0 := by
      rw [← (isReal_iff.1 hw).coe_embedding_apply]
      exact Complex.ofReal_im _
    simp [infinitePlaceGridIndex, h0]
  · rw [Finset.mem_product]
    exact ⟨hbound _ hReLe, hbound _ hImLe3⟩

theorem card_layer_band (N : ℕ) : (layerBand (K := K) N).card = (2 * N + 1) ^ Module.finrank ℚ K := by
  classical
  rw [layerBand, Fintype.card_piFinset]
  have hI : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [apply_ite Finset.card, Finset.card_product, hI, Finset.card_singleton, mul_one]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← pow_two, ← pow_mul, ← pow_add,
    ← card_add_two_mul_card_eq_rank, mul_comm 2]
  congr 2
  · rw [nrRealPlaces, Fintype.card_subtype]
  · rw [nrComplexPlaces, Fintype.card_subtype]
    simp only [← not_isReal_iff_isComplex]

end ZeroEstimates
