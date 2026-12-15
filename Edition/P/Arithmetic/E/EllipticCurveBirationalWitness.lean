/- Reading edition
Gives an explicit nonzero polynomial whose nonvanishing ensures that points of y² = x³ + x
+ 2 are recovered rationally from certain squared expressions, witnessing a birational
correspondence.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples
    ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace birational_witness

theorem coordinates_mem_of_octic_image_mem {K : Type} [Field K] [CharZero K] (F : Subfield K) (x y : K)
    (hP : y ^ 2 = x ^ 3 + x + 2) (h0 : (x ^ 2 + 3 - 2 * y) ^ 2 ∈ F)
    (h1 : (x ^ 2 + 3 + 2 * y) ^ 2 ∈ F) (h2 : -2 * (x + 1) ^ 4 ∈ F) (ht : x + 1 ≠ 0)
    (hq : x ^ 2 + 3 ≠ 0) (hA : (x + 1) ^ 2 + 4 ≠ 0) (hB : (x + 1) ^ 4 + 16 ≠ 0)
    (hLBound2 : (x - 1) ^ 4 + 8 * (x + 1) ^ 2 ≠ 0)
    (hL2 : (x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2 ≠ 0)
    (hCubeLower : (x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2 ≠ 0) :
    x ∈ F ∧ y ∈ F := by
  have hQ : ∀ q : ℚ, (q : K) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have c2 : (2 : K) ∈ F := by exact_mod_cast hQ 2
  have slotLabels : (4 : K) ∈ F := by exact_mod_cast hQ 4
  have hC8Le : (8 : K) ∈ F := by exact_mod_cast hQ 8
  have hSmallConst : (16 : K) ∈ F := by exact_mod_cast hQ 16
  have hw : (x + 1) ^ 4 ∈ F := by
    have e : (x + 1) ^ 4 = -(-2 * (x + 1) ^ 4) / 2 := by ring
    rw [e]; exact F.div_mem (F.neg_mem h2) c2
  have hzAux6 : (x ^ 2 + 3) * y ∈ F := by
    have e : (x ^ 2 + 3) * y = ((x ^ 2 + 3 + 2 * y) ^ 2 - (x ^ 2 + 3 - 2 * y) ^ 2) / 8 := by ring
    rw [e]; exact F.div_mem (F.sub_mem h1 h0) hC8Le
  have hm : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x - 1) ^ 8 := by
    linear_combination (-4 * (2 * (x ^ 2 + 3) ^ 2 - 4 * y ^ 2 - 4 * (x ^ 3 + x + 2))) * hP
  have hz2 : ((x ^ 2 + 3) * y) ^ 2 = (x ^ 2 + 3) ^ 2 * (x ^ 3 + x + 2) := by
    linear_combination (x ^ 2 + 3) ^ 2 * hP
  obtain ⟨W, hW⟩ : ∃ W : K, W = -(x - 1) ^ 2 / (2 * (x + 1)) := ⟨_, rfl⟩
  have hr : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = W ^ 4 := by
    rw [hm, hW]; field_simp; ring
  have hc : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W := by
    rw [hz2, hW]; field_simp; ring
  have hMulLe24 : exceptional_quadruple_finiteness.Lw W ≠ 0 := by
    have e : exceptional_quadruple_finiteness.Lw W = ((x - 1) ^ 4 + 8 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2) / (32 * (x + 1) ^ 6) := by
      unfold exceptional_quadruple_finiteness.Lw; rw [hW]; field_simp; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hLBound2 hL2) hCubeLower)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have hrMap : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) ∈ F :=
    F.div_mem (F.mul_mem h0 h1) (F.mul_mem hSmallConst hw)
  have hcF : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) ∈ F :=
    F.sub_mem F.one_mem (F.div_mem (F.pow_mem hzAux6 2) (F.mul_mem slotLabels hw))
  have hScale3 : W ∈ F := by
    rw [exceptional_quadruple_finiteness.recover_parameter_from_powers W _ _ hr hc hMulLe24]
    generalize (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = r at hrMap
    generalize 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = c at hcF
    have widthFactor : (5 : K) ∈ F := by exact_mod_cast hQ 5
    have hFortyFiveMem : (45 : K) ∈ F := by exact_mod_cast hQ 45
    have hForty2 : (40 : K) ∈ F := by exact_mod_cast hQ 40
    have hThirtyFour : (34 : K) ∈ F := by exact_mod_cast hQ 34
    have sixtyFour : (64 : K) ∈ F := by exact_mod_cast hQ 64
    refine F.div_mem (F.neg_mem ?_) ?_
    · exact F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem widthFactor (F.pow_mem hcF 2))
        (F.mul_mem (F.mul_mem slotLabels hcF) hrMap)) (F.mul_mem hSmallConst hcF)) (F.mul_mem hFortyFiveMem hrMap)
    · exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem c2 (F.pow_mem hcF 2))
        (F.mul_mem hForty2 hcF)) (F.mul_mem hThirtyFour hrMap)) sixtyFour
  obtain ⟨a, ha⟩ : ∃ a : K, a = 4 - 2 * W := ⟨_, rfl⟩
  have haF : a ∈ F := by rw [ha]; exact F.sub_mem slotLabels (F.mul_mem c2 hScale3)
  have ha' : a = ((x + 1) ^ 2 + 4) / (x + 1) := by rw [ha, hW]; field_simp; ring
  have hNonzero : a ^ 3 - 8 * a ≠ 0 := by
    have e : a ^ 3 - 8 * a = ((x + 1) ^ 2 + 4) * ((x + 1) ^ 4 + 16) / (x + 1) ^ 3 := by
      rw [ha']; field_simp; ring
    rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ ht)
  have hX : x + 1 = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) := by
    rw [eq_div_iff hNonzero, ha']; field_simp; ring
  have hxF : x ∈ F := by
    have e : x = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) - 1 := by
      rw [← hX]; ring
    rw [e]
    refine F.sub_mem (F.div_mem (F.add_mem hw (F.mul_mem slotLabels (F.sub_mem (F.pow_mem haF 2) slotLabels))) ?_)
      F.one_mem
    exact F.sub_mem (F.pow_mem haF 3) (F.mul_mem hC8Le haF)
  refine ⟨hxF, ?_⟩
  have e : y = (x ^ 2 + 3) * y / (x ^ 2 + 3) := by field_simp
  rw [e]
  have finiteness_branch_of_auxiliary_results : (3 : K) ∈ F := by exact_mod_cast hQ 3
  exact F.div_mem hzAux6 (F.add_mem (F.pow_mem hxF 2) finiteness_branch_of_auxiliary_results)

def d : Polynomial ℚ :=
  (Polynomial.X + 1) * (Polynomial.X ^ 2 + 3) * ((Polynomial.X + 1) ^ 2 + 4) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      32 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 2 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      2 * (Polynomial.X + 1) ^ 2)

end birational_witness

theorem birational_witness : Birational2 := by
  refine ⟨birational_witness.d, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [birational_witness.d] at this
  · rintro K _ _ F ⟨x, y⟩ hP hd hF
    simp only [birational_witness.d, map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one] at hd
    simp only [mul_ne_zero_iff] at hd
    obtain ⟨⟨⟨⟨⟨⟨ht, hq⟩, hA⟩, hB⟩, hLBound2⟩, hL2⟩, hCubeLower⟩ := hd
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [ellipticToOctic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    exact birational_witness.coordinates_mem_of_octic_image_mem F x y hP h0 h1 h2 ht hq hA hB hLBound2 hL2 hCubeLower

end ArithmeticCore.PlaneOctic2
