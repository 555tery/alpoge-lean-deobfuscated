/- Reading edition
Bounds polynomial evaluations by total degree and combines estimates for the first two
Witt coordinates to control the auxiliary expression and its leading multiple.
-/

import P.Arithmetic.W.WeightedWittReductionModuloRelations

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem aeval_pair_mem_weight_at_most_of_homogeneous {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : CombinationSystem p 2 ι} (hx : x ∈ weightAtMost p _ (PrimeFieldClosure p) ω c) (hy : y ∈ weightAtMost p _ (PrimeFieldClosure p) ω c) :
    aeval ![x, y] F ∈ weightAtMost p _ (PrimeFieldClosure p) ω (δ * c) :=
  weightAtMost_pow_le ω c δ (aeval_homogeneous_mem_pow hF hx hy)

theorem aeval_mem_weightAtMost_totalDegree {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → CombinationSystem p 2 ι)
    (hx : ∀ i, x i ∈ weightAtMost p _ (PrimeFieldClosure p) ω c) (F : MvPolynomial σ (PrimeFieldClosure p)) :
    aeval x F ∈ weightAtMost p _ (PrimeFieldClosure p) ω (F.totalDegree * c) := by
  have h1 : (1 : CombinationSystem p 2 ι) ∈ weightAtMost p _ (PrimeFieldClosure p) ω 0 := by
    rw [mem_weightAtMost_iff]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [indexWeight]
  have hProdBound : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ weightAtMost p _ (PrimeFieldClosure p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s has_transfer ih =>
      rw [Finset.prod_insert has_transfer, Finset.sum_insert has_transfer]
      exact mul_mem_weightAtMost (pow_mem_weight_le (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weight_at_most_mono14 ?_ (hProdBound d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem mapped_poly_mem_weightAtMost_degree (g : MvPolynomial ι ℤ) : frobeniusSymbol p 2 g ∈ weightAtMost p _ (PrimeFieldClosure p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aeval_mem_weightAtMost_totalDegree (p := p) (ω := 1) zero_le_one
    (fun l : ι => (wittVariables p (fun _ : ι => 2) (PrimeFieldClosure p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [wittVariables, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact x_pow_mem_weight_at_most _ p (le_of_eq (by simp only [coordWeight, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (PrimeFieldClosure p)) g)
  refine weight_at_most_mono14 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : RelationIndex3 r)

def Small2 (x : WittVector p (CombinationSystem p 2 (Constraint r))) : Prop :=
  x.coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (1 / p) ⊓ weightAtMost p _ (PrimeFieldClosure p) (fun l => (lossWeight r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 ⊓ weightAtMost p _ (PrimeFieldClosure p) (fun l => (lossWeight r l : ℝ)) 1

theorem small_symbol_x_of_loss_weight_eq_one (l : Constraint r) (hl : lossWeight r l = 1) : Small2 (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : Constraint r → ℝ} {γ : ℝ} (v : CoordIndex fun _ : Constraint r => 2), ω v.1.1 * coordWeight p v ≤ γ →
      (X v : CombinationSystem p 2 (Constraint r)) ∈ weightAtMost p _ (PrimeFieldClosure p) ω γ := fun v h => by
    simpa using x_pow_mem_weight_at_most (p := p) v 1 (by simpa using h)
  rw [Small2, symbol_X_coeff_zero, symbol_X_coeff_one]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (coord_weight_eq_one_div_of_index_zero _ rfl) | exact le_of_eq (coordWeight_of_index_one2 _ rfl)

theorem small_add (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) {x y : WittVector p (CombinationSystem p 2 (Constraint r))} (hx : Small2 x)
    (hy : Small2 y) : Small2 (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : Constraint r → ℝ, x.coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) ω (1 / p) → y.coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (teichmullerSumCoeffOne p) ∈ weightAtMost p _ (PrimeFieldClosure p) ω 1 := fun ω h₁ h₂ => by
    have := aeval_pair_mem_weight_at_most_of_homogeneous (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [add_coeff_one hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem small_symbol_of_selected_pair (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) (g : MvPolynomial (Constraint r) ℤ)
    (hg : g = f.selectedLinearForm ∨ g = f.snd) : Small2 (symbol p 2 g) := by
  have ha := small_symbol_x_of_loss_weight_eq_one (p := p) (Sum.inl 0 : Constraint r) rfl
  have hb := small_symbol_x_of_loss_weight_eq_one (p := p) (Sum.inl 1 : Constraint r) rfl
  have hab : Small2 (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (Constraint r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (Constraint r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact small_add hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [RelationIndex3.selectedLinearForm]
    generalize f.eventual_base_mem = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [RelationIndex3.snd]
    generalize f.eventual_base_mem = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem auxiliary_expr_weight_le_three (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)} (hh : IsBalancedHomogeneousPair B A) :
    wittForm B A (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := small_symbol_of_selected_pair f hs hp _ (Or.inl rfl)
  have hy := small_symbol_of_selected_pair f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : wittDeterminant (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 2 :=
    sub_mem (weight_at_most_mono14 (by rw [hpp]; norm_num) (mul_mem_weightAtMost (pow_mem_weight_le hx.1.1 p) hy.2.1))
      (weight_at_most_mono14 (by rw [hpp]; norm_num) (mul_mem_weightAtMost (pow_mem_weight_le hy.1.1 p) hx.2.1))
  rw [wittForm]
  refine add_mem (weight_at_most_mono14 ?_ (mul_mem_weightAtMost (aeval_pair_mem_weight_at_most_of_homogeneous hB hx.1.1 hy.1.1) hW))
    (weight_at_most_mono14 ?_ (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le hx.1.1 p) (pow_mem_weight_le hy.1.1 p)) (aeval_pair_mem_weight_at_most_of_homogeneous hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem lead_mul_auxiliary_weight_bound (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)} (hh : IsBalancedHomogeneousPair B A) :
    frobeniusSymbol p 2 f.lead * wittForm B A (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (degreeBound14 r) := by
  have hX : ∀ l : Constraint r, (X l : MvPolynomial (Constraint r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.selectedLinearForm.totalDegree ≤ 1 := by
    simp only [RelationIndex3.selectedLinearForm]; generalize f.eventual_base_mem = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [RelationIndex3.snd]; generalize f.eventual_base_mem = i
    fin_cases i <;> exact hX _
  have hunit : f.scaleParameter.totalDegree ≤ 1 := by
    simp only [RelationIndex3.scaleParameter]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [RelationIndex3.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [RelationIndex3.constraintVariable]; omega
      · have := hX (Sum.inr (f, 4)); simp only [RelationIndex3.constraintVariable]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.constraintVariable 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [RelationIndex3.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [RelationIndex3.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [RelationIndex3.e]
  have hStep17 : 3 * f.e + 3 ≤ degreeBound14 r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [degreeBound14]; omega
  refine weight_at_most_mono14 ?_ (mul_mem_weightAtMost (mapped_poly_mem_weightAtMost_degree f.lead) (auxiliary_expr_weight_le_three f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ degreeBound14 r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ degreeBound14 r)
  exact this

end ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound

namespace ArithmeticCore.Flat.ExplicitAbc

theorem symbol_bounds_implication : SymbolBoundsImplication := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨WittFormWeightedSpanBound.auxiliary_expr_weight_le_three f hs hp hh, WittFormWeightedSpanBound.lead_mul_auxiliary_weight_bound f hs hp hh,
    WeightedWittReduction.lead_mul_auxiliary_mem_mod_relations f hs hp he hh hg⟩

end ArithmeticCore.Flat.ExplicitAbc
