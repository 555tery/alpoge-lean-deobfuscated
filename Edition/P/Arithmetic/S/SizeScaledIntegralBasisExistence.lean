/- Reading edition
Upgrades controlled lattice pairs, or any integral spanning basis under a uniform
threshold hypothesis, into integral spanning bases with parameter J bounded by an iterated
growth function times size.
-/

module
public import P.Arithmetic.B.BoundedIntegralLatticeGenerators
public import P.Arithmetic.P.ProductHeightBoundsUnderLinearChanges
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.B.BoundedRationalBasisRepresentations
public import P.Arithmetic.H.HalvingArgumentForIntegralBases

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : Datum3 g d}

theorem Datum3.hasControlledLatticePair.exists_basis_of_controlled_size (hG : Good G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.hasControlledLatticePair B) : ∃ e, X.IsIntegralSpanningBasis ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', alpha2, hf, hf', hloc, hΛ, hN, hmul, hLamBound, hLamEq⟩ := h
  have hEvalEq4 := product_height_of_integral_basis_pairs hB hf hf' hΛ hN hmul hLamBound hLamEq
  obtain ⟨N₀, hN₀, hSpanEq16, hidx⟩ := hf.index
  obtain ⟨P, hP, hSpan, hMemSpan3⟩ := exists_bounded_lattice_generators hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (eight_genus_sub_eight_le_iterate hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num))
        (hG.up (hG.scheme_sub_le_sum_pair hg) (by omega))) (by omega)
  have hGrowth : 9 ≤ L := hG.up (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.val_prod_le_add (le_refl T) (hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i :=
        i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have hCAux2 : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have hOneLe3 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have hNineLe2 : (9 : ℝ) ≤ L := by exact_mod_cast hGrowth
  have hsize : 1 ≤ X.size := one_le_conductor_size _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := one_add_log_discr_le_conductor_size _
  have hlog : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact hSpanEq16
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hLBound : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have hBLe8 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have hHeightBound31 : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) hLBound])
  have he := HasBoundedProductCoordinates.bounded_comp (i := i + 10) hG (hEvalEq4.mono hBLe8) hm hn (by positivity) hHeightBound31
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨hMemSpan3.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg hLBound hB, mul_nonneg hLBound (by linarith : (0 : ℝ) ≤ X.size)]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 hT0
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCAux2 (by linarith)
  · obtain ⟨hle, hLocalMax⟩ := hloc l hl
    exact local_integral_span_eq_of_clearing hSpan hle (fun c hc h hh => (X.place l hl).smul_mem_unitSublattice hc hh) hLocalMax

theorem UniformDatumThreshold.exists_basis_of_controlled_size (hG : Good G) (h : UniformDatumThreshold G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.hasNoSmallResidueChars (gridCoefficientBound g)) (he : ∃ J e, X.IsIntegralSpanningBasis J e) :
    ∃ e, X.IsIntegralSpanningBasis ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, hJLeExp⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have hOneLeC5 : 1 ≤ C₀ := hG.up (hG.one_le_bound3 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i :=
      i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have hProd : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have hImageBound7 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.iterate_growth_le_tower (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := one_le_conductor_size _
  have hTPos : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.one_le_bound3 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have hPhiAux2 : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast hImageBound7
  have hOneLeCReal : (1 : ℝ) ≤ C₀ := by exact_mod_cast hOneLeC5
  obtain ⟨J', hJ', e', hOneLeE4⟩ := exists_le_of_halving_step (P := fun J => ∃ e, X.IsIntegralSpanningBasis J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, hJLeExp⟩ fun J ⟨e, he⟩ hIndexJ => by
      have hbAux4 : (G b' : ℝ) * X.size ≤ J := by rw [hProd]; exact hIndexJ
      have hMeasurable := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he hbAux4
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at hPhiAux2
        nlinarith
      have hJNonneg : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', hOneLeE4⟩ := Datum3.hasControlledLatticePair.exists_basis_of_controlled_size hG hg hd (by positivity) hMeasurable
      refine ⟨e', hOneLeE4.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', hOneLeE4.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.iterate_growth_le_tower (by omega) le_rfl

end ArithmeticCore.FrobeniusProjectiveFiltration
