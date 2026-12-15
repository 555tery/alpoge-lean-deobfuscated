/- Reading edition
Combines a shifted Witt determinant identity with weighted polynomial estimates to place
the leading multiple of the auxiliary expression in a controlled submodule modulo
relations.
-/

import P.Arithmetic.W.WeightedSpanFiltration

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc.WeightedWittReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields WittFormWeightedSpanBound
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : RelationIndex3 r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem symbol_mul (x y : MvPolynomial (Constraint r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem symbol_pow (x : MvPolynomial (Constraint r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem symbol_sub (x y : MvPolynomial (Constraint r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem selected_pair_coeff_weight_bounds : (symbol p 2 f.selectedLinearForm).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 := by
  have ha := symbol_X_coeff_weights (p := p) 1 (Sum.inl 0 : Constraint r)
  have hb := symbol_X_coeff_weights (p := p) 1 (Sum.inl 1 : Constraint r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (Constraint r) ℤ)).coeff 0 ∈
      weightAtMost p _ (PrimeFieldClosure p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (Constraint r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold RelationIndex3.selectedLinearForm RelationIndex3.snd
  generalize f.eventual_base_mem = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem loss_weight_identities_and_exponent_bound : f.e * f.lossWeight 2 = f.k * f.lossWeight 0 + f.e * f.lossWeight 1 ∧ f.lossWeight 3 = 7 ∧ f.lossWeight 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ degreeBound14 r := by
  have h : degreeBound14 r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold degreeBound14; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show RelationIndex3.e (.inl x) * (21 * RelationIndex3.k (.inl x) + 20) =
        RelationIndex3.k (.inl x) * (7 * RelationIndex3.e (.inl x)) + RelationIndex3.e (.inl x) * (14 * RelationIndex3.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem exists_shifted_determinant_error (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) (hg : ∀ v, f.OrderConditions (o v) (G v)) :
    ∃ (u : ℕ) (Z : CombinationSystem p 2 (Constraint r)), f.formWeight 2 = u + 1 ∧
      f.leadWeight = 2 * u + f.e * f.lossWeight 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.scaleParameter).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 u fun _ => 0) ∧
      (symbol p 2 f.scaleParameter).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (1 / p) ∧ (symbol p 2 f.scaleParameter).coeff 1 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 ∧
      Z ∈ monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.scaleParameter).coeff 0 ^ p) ^ 2 * wittDeterminant (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) =
        wittDeterminant (symbol p 2 f.top) (symbol p 2 f.scaleParameter * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.scaleParameter = 1 := by
      rw [RelationIndex3.scaleParameter, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [RelationIndex3.formWeight, hf], by simp [RelationIndex3.leadWeight, RelationIndex3.formWeight, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact mem_weightSpan_mono (mem_weightSpan_of_weights le_rfl (one_mem_weight_at_most_zero9 _) (one_mem_weight_at_most_zero9 _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact weight_at_most_mono14 (by positivity) (one_mem_weight_at_most_zero9 _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, RelationIndex3.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := loss_weight_identities_and_exponent_bound f
    have hu : f.scaleParameter = f.constraintVariable 3 := by rw [RelationIndex3.scaleParameter, hf, if_pos rfl]
    have ht : f.top = f.constraintVariable 3 * f.selectedLinearForm - f.constraintVariable 4 * f.snd := by rw [RelationIndex3.top, hf, if_pos rfl]
    have hε := symbol_x_coeff_mem (p := p) (w := lossWeight r) (g := f.tripleForm) (m := f.formWeight) (o := o) (.inr (f, 3))
    have hA := symbol_x_coeff_mem (p := p) (w := lossWeight r) (g := f.tripleForm) (m := f.formWeight) (o := o) (.inr (f, 4))
    have hd := symbol_X_coeff_weights (p := p) 1 (.inr (f, 3) : Constraint r)
    rw [show lossWeight r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show lossWeight r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.selectedLinearForm).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 1 :=
      mem_scaledWeightSpan_mono (symbol_coeff_zero_mem (g := f.tripleForm) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 1 :=
      symbol_coeff_zero_mem (g := f.tripleForm) 1
    have z₁ := mul_mem_weightSpan (pow_mem_weightSpan (lift_mem_C hl') 2) (sub_mem (mul_mem_weightSpan (lift_mem_C hA.1) hε.2) (mul_mem_weightSpan (lift_mem_C hε.1) hA.2))
    have z₂ := mul_mem_weightSpan (lift_mem_C (mul_mem_add_bounds hε.1 hl'))
      (scaledWeightSpan_pow_p_le (aeval_homogeneous_mem_pow (hs p hp).1 (mul_mem_add_bounds hε.1 hl) (neg_mem (mul_mem_add_bounds hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [RelationIndex3.formWeight, hf], by simp [RelationIndex3.leadWeight, RelationIndex3.formWeight, hf], hε.1, hd.1, hd.2,
      add_mem (mem_weightSpan_mono z₁ (by norm_num) (by norm_num) fun v => ?_) (mem_weightSpan_mono z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).auxiliary_structure_of_components.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).auxiliary_structure_of_components.2.2.2 hf]
    · simp only [RelationIndex3.constraintVariable, symbol_sub, symbol_mul, wittDeterminant, sub_coeff_one hs hp, mul_coeff_one2 hs hp, mul_coeff_zero2,
        sub_coeff_zero, sub_pow_char, mul_pow]
      ring

private theorem carry_term_mem_weighted_submodule (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) {n L Y E M : WittVector p (CombinationSystem p 2 (Constraint r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 b fun v => o v 3)
    (hYCoeff2 : Y.coeff 1 ∈ monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 c fun v => o v 4)
    (hECoeff : E.coeff 1 ∈ monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.OrderConditions (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (teichmullerSumCoeffOne p) ∈
      monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [mul_coeff_one2 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), mul_coeff_zero2, pow_coeff_zero, pow_coeff_zero,
    pow_coeff_zero]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine mem_weightSpan_mono (mul_mem_weightSpan (mul_mem_weightSpan (lift_mem_C hM) (pow_mem_weightSpan (lift_mem_C hL) (e + 1)))
      (pow_coeff_one_mem_weightSpan hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).auxiliary_structure_of_components.2.2.1]]
  · refine mem_weightSpan_mono (mul_mem_weightSpan (pow_mem_weightSpan (lift_mem_C hM) (e + 2)) (mul_mem_weightSpan (lift_mem_C (pow_mem_scaledWeightSpan hY k))
      (pow_coeff_one_mem_weightSpan hs hp hE hECoeff (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).auxiliary_structure_of_components.2.1, rel v]]
  · refine mem_weightSpan_mono (mul_mem_weightSpan (pow_mem_weightSpan (lift_mem_C hM) (e + 2)) (mul_mem_weightSpan (lift_mem_C (pow_mem_scaledWeightSpan hE (e + 1)))
      (pow_coeff_one_mem_weightSpan hs hp hY hYCoeff2 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).auxiliary_structure_of_components.1, rel v]]
  · refine mem_weightSpan_mono (mul_mem_weightSpan (lift_mem_C hM) (scaledWeightSpan_pow_p_le (aeval_homogeneous_mem_pow (hs p hp).1
      (mem_scaledWeightSpan_mono (mul_mem_add_bounds (pow_mem_scaledWeightSpan hn (e + 1)) (pow_mem_scaledWeightSpan hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (mul_mem_add_bounds (mul_mem_add_bounds (pow_mem_scaledWeightSpan hY k) (pow_mem_scaledWeightSpan hE (e + 1))) (pow_mem_scaledWeightSpan hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).auxiliary_structure_of_components.1, (hg v).nonneg 3, rel v]]

private theorem homogeneous_eval_mul_weight_bounds (hg : ∀ v, f.OrderConditions (o v) (G v)) {B : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.selectedLinearForm).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ weightAtMost p _ (PrimeFieldClosure p) 1 1 ∧
    ∀ x ∈ monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o (degreeBound14 r - 1) (f.leadWeight + 2)
      fun v => f.leadOrder (o v) + G v, aeval ![(symbol p 2 f.selectedLinearForm).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        weightedProductSpan p (lossWeight r) f.tripleForm f.formWeight o (degreeBound14 r) (f.leadWeight + 5 / 2 + 1 / (2 * p))
          fun v => f.leadOrder (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, hLossBound, -⟩ := selected_pair_coeff_weight_bounds (p := p) f
  have hl : (symbol p 2 f.selectedLinearForm).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 1 :=
    mem_scaledWeightSpan_mono (symbol_coeff_zero_mem (g := f.tripleForm) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 1 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨weight_at_most_mono14 (by linarith) (weightAtMost_pow_le _ _ δ (aeval_homogeneous_mem_pow hB dl hLossBound)), fun x hx => weightSpan_le_nat _
    (mem_weightSpan_mono (mul_mem_weightSpan (weightSpan_pow_le δ (aeval_homogeneous_mem_pow hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem relation_symbol_and_lead_eq {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.constraintPolynomial = symbol p 2 (f.constraintVariable 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.constraintVariable 0) ^ f.k * symbol p 2 (f.constraintVariable 1) ^ (e + 1) * (symbol p 2 f.scaleParameter * symbol p 2 f.snd) ^ (e + 1) ∧
    frobeniusSymbol p 2 f.lead = ((symbol p 2 f.scaleParameter).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.constraintVariable 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [RelationIndex3.constraintPolynomial, he]
    simp only [symbol_sub, symbol_mul, symbol_pow]
    ring
  · rw [lift_eq_symbol_coeff_zero_pow, RelationIndex3.lead, he, Nat.add_sub_cancel]
    simp only [symbol_mul, symbol_pow, mul_coeff_zero2, pow_coeff_zero]
    ring

private theorem shifted_determinant_expansion {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem lead_mul_auxiliary_mem_mod_relations (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)}
    (hh : IsBalancedHomogeneousPair B A) (hg : ∀ v, f.OrderConditions (o v) (G v)) :
    frobeniusSymbol p 2 f.lead * wittForm B A (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) ∈
    weightedProductSpan p (lossWeight r) f.tripleForm f.formWeight o (degreeBound14 r) (f.leadWeight + 5 / 2 + 1 / (2 * p))
      (fun v => f.leadOrder (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      truncatedRelationSpace p 2 (degreeBound14 r) RelationIndex3.constraintPolynomial := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨hMAux, scaled_bound_mul⟩ := homogeneous_eval_mul_weight_bounds f hg hB δ₁ δ₂
  obtain ⟨-, hDeltaBound16⟩ := homogeneous_eval_mul_weight_bounds f hg hA δ₁ δ₂
  obtain ⟨u, Z, hMinpolyEval, hDegEq3, hU, hZSpan, hUBound10, hDataZ, hW⟩ := exists_shifted_determinant_error f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := loss_weight_identities_and_exponent_bound f
  obtain ⟨-, hLossEq, dl₁⟩ := selected_pair_coeff_weight_bounds (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := relation_symbol_and_lead_eq (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.selectedLinearForm).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 0 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (1 : ℕ) fun v => o v 1 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (u + 1) fun v => o v 2 :=
    mem_scaledWeightSpan_mono (symbol_coeff_zero_mem (g := f.tripleForm) 2) le_rfl (by rw [hMinpolyEval, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.constraintVariable 2)).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (f.lossWeight 2) fun v => o v 5 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 5
  have hM : (symbol p 2 f.scaleParameter * symbol p 2 f.snd).coeff 0 ∈
      scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 2 (u + 1) fun v => o v 1 := by
    rw [mul_coeff_zero2]
    exact mem_scaledWeightSpan_mono (mul_mem_add_bounds hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := mul_mem_weightSpan (lift_mem_C (pow_mem_scaledWeightSpan hn (e + 1))) (pow_mem_weightSpan (lift_mem_C hL) e)
  rw [← pow_coeff_zero (symbol p 2 (f.constraintVariable 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step hDegEq3 he
  have opposite_step_neg_eq : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ degreeBound14 r := by exact_mod_cast step
  have hDegCast : (f.leadWeight : ℝ) = 2 * u + (e + 1) * f.lossWeight 2 + e * (u + 1) := by exact_mod_cast hDegEq3
  have order : ∀ v, f.leadOrder (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [RelationIndex3.leadOrder, hfe, Nat.cast_succ, add_sub_cancel_right]
  have inverseNormIntegral : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).auxiliary_structure_of_components.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).auxiliary_structure_of_components.2.2.2 hf]
  have t₀ := scaled_bound_mul _ (mem_weightSpan_mono (mul_mem_weightSpan hN hDataZ) (by push_cast; linarith only [opposite_step_neg_eq, e₁, k₁])
    (by push_cast; linarith only [hDegCast]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.constraintVariable 0)).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (f.lossWeight 0) fun v => o v 3 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 3
  have hE : (symbol p 2 (f.constraintVariable 1)).coeff 0 ∈ scaledWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (f.lossWeight 1) fun v => o v 4 :=
    symbol_coeff_zero_mem (g := f.tripleForm) 4
  have second : ∀ i, (symbol p 2 (f.constraintVariable i)).coeff 1 ∈
      monomialWeightSpan p (lossWeight r) f.tripleForm f.formWeight o 1 (f.lossWeight i) fun _ => 0 := fun i =>
    (symbol_x_coeff_mem (p := p) (w := lossWeight r) (g := f.tripleForm) (m := f.formWeight) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.lossWeight 2 = f.k * f.lossWeight 0 + (e + 1) * f.lossWeight 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := scaled_bound_mul _ (mem_weightSpan_mono (carry_term_mem_weighted_submodule f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [opposite_step_neg_eq]) (by linarith only [hDegCast]) fun v => by linarith only [order v])
  have t₂ := hDeltaBound16 _ (mem_weightSpan_mono (mul_mem_weightSpan (mul_mem_weightSpan (pow_mem_weightSpan (lift_mem_C hU) 2) hN) (mul_mem_weightSpan (lift_mem_C hl) (lift_mem_C hl')))
    (by push_cast; linarith only [opposite_step_neg_eq, e₁, k₁]) (by push_cast; linarith only [hDegCast])
    fun v => by push_cast; linarith only [order v, inverseNormIntegral v])
  have s₀ := symbol_coeff_zero_pow_mul_mem (p := p) (k := degreeBound14 r) (by omega) RelationIndex3.constraintPolynomial f
    (weight_at_most_mono14 (by rw [pp]; linarith only [opposite_step_neg_eq, e₁, k₁]) (mul_mem_weightAtMost hMAux
      (add_mem (mul_mem_weightAtMost (pow_mem_weight_le hZSpan p) dl₁) (mul_mem_weightAtMost (pow_mem_weight_le hLossEq p) hUBound10))))
  have s₁ := symbol_coeff_one_mul_mem (p := p) (k := degreeBound14 r) (by omega) RelationIndex3.constraintPolynomial f
    (weight_at_most_mono14 (by rw [mul_add, pp]; linarith only [opposite_step_neg_eq, e₁, k₁]) (mul_mem_weightAtMost hMAux (pow_mem_weight_le (mul_mem_weightAtMost hZSpan hLossEq) p)))
  rw [← mul_coeff_one2 hs hp] at s₀
  rw [← mul_coeff_zero2] at s₁
  have key := mul_witt_determinant_eq_sub_expansion hs hp (symbol p 2 (f.constraintVariable 2) ^ (e + 1))
    (symbol p 2 (f.constraintVariable 0) ^ f.k * symbol p 2 (f.constraintVariable 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.scaleParameter * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : PrimeFieldClosure p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (PrimeFieldClosure p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, wittForm, shifted_determinant_expansion _ _ _ _ key hW]
  exact sum

end ArithmeticCore.Flat.ExplicitAbc.WeightedWittReduction
