/- Reading edition
Combines cardinality and height estimates with evaluation compatibility, arithmetic
representations, and Witt certificates to derive the slope two bound by contradiction.
-/

import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.NumberFields.L.LogHouseProductAndNormBoundsPart2
import P.NumberFields.N.NumberFieldHeightRecursionProperties
import P.NumberFields.B.BinaryCubicRadicalComparison

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields Module IsDedekindDomain
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace SlopeTwoFromArithmeticInputs

theorem card_classes_le_card_constraints (r : ℕ) : Fintype.card (RelationIndex3 r) ≤ Fintype.card (Constraint r) := by
  simp only [Constraint, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem combined_span_mono (r : ℕ) (hr : 1 ≤ r) : 8 * (r + 1) ^ 3 ≤ power2 r * degreeBound14 r + 1 := by
  simp only [power2, degreeBound14]
  have h : 1 ≤ 10 ^ 5 * r := by omega
  calc 8 * (r + 1) ^ 3 = 1 * (8 * (r + 1) ^ 3) := by ring
    _ ≤ 10 ^ 5 * r * (8 * (r + 1) ^ 3) := Nat.mul_le_mul_right _ h
    _ ≤ _ := Nat.le_succ _

theorem card_constraint_le (r : ℕ) (hr : 1 ≤ r) : Fintype.card (Constraint r) ≤ representationSize r := by
  have hq := combined_span_mono r hr
  have h6 : (power2 r * degreeBound14 r + 1) ^ 2 ≤ representationSize r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (8 * (r + 1) ^ 3) ^ 2 ≤ (power2 r * degreeBound14 r + 1) ^ 2 := Nat.pow_le_pow_left hq 2
  have hc : Fintype.card (Constraint r) ≤ (8 * (r + 1) ^ 3) ^ 2 := by
    simp only [Constraint, RelationIndex3, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring_nf
    nlinarith [Nat.zero_le (r ^ 6), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 3), Nat.zero_le r]
  omega

theorem three_le_representation_size (r : ℕ) (hr : 1 ≤ r) : 3 ≤ representationSize r := by
  have hq := combined_span_mono r hr
  have h1 : (power2 r * degreeBound14 r + 1) ^ 1 ≤ representationSize r :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  rw [pow_one] at h1
  omega

theorem log_norm_triple_product_le {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb :
    BoundedIntegralRepresentation x θ a b) :
    logNorm2 (a * b * (a + b)) ≤ 3 * θ := by
  have h1 := (CoordDual.log_house_product_and_norm_bounds F (a * b * (a + b)) 1).2
  have h2 := (CoordDual.log_house_product_and_norm_bounds F (a * b) (a + b)).1
  have h3 := (CoordDual.log_house_product_and_norm_bounds F a b).1
  obtain ⟨ha, hb', hab, -⟩ := hb.le
  linarith

theorem base_height_parameter_nonneg {F : Type} [Field F] [NumberField F] {x : F} {θ : ℝ} {a b : 𝓞 F} (hb :
    BoundedIntegralRepresentation x θ a b) :
    0 ≤ θ :=
  le_trans (Real.log_nonneg (le_max_left _ _)) hb.le.1


theorem cast_clipped_floor (t : ℕ) : ((clippedFloor t : ℕ) : ℝ) = 30 * ((t : ℝ) + 1) := by
  simp [clippedFloor]

theorem terminal_bounds_of_height_violation (t : ℕ) (h N L l X c : ℝ) (hN : 0 ≤ N) (hL : 0 ≤ L) (hl : 1 ≤ l) (hX : l ^ 2 ≤ X) (hc : 0 ≤ c)
    (hlt : (2 + 1 / ((t : ℝ) + 1)) * N + (2 + 1 / ((t : ℝ) + 1)) * L + (c + 40 * ((clippedFloor t : ℕ) : ℝ) ^ 2) * X < h) :
    h + 320 * (l ^ 2 + L) ≤ 500 * h ∧ 40 * ((clippedFloor t : ℕ) : ℝ) ^ 2 ≤ h ∧
    N + (1 + 2 / ((clippedFloor t : ℕ) : ℝ)) * L ≤ (1 / 2 - 4 / ((clippedFloor t : ℕ) : ℝ)) * h ∧ c * X ≤ h := by
  rw [cast_clipped_floor] at hlt ⊢
  set s : ℝ := 1 / ((t : ℝ) + 1) with hs
  have htLower : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; exact htLower
  have e2 : 2 / (30 * ((t : ℝ) + 1)) = s / 15 := by rw [hs]; field_simp; ring
  have hEstimate12 : 4 / (30 * ((t : ℝ) + 1)) = 2 * s / 15 := by rw [hs]; field_simp; ring
  rw [e2, hEstimate12]
  have hm : (36000 : ℝ) ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 := by nlinarith
  have hLogTwo3 : (1 : ℝ) ≤ l ^ 2 := by nlinarith
  have hX1 : (1 : ℝ) ≤ X := le_trans hLogTwo3 hX
  have hConstLe : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have hIff : 36000 * l ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hm1 : 40 * (30 * ((t : ℝ) + 1)) ^ 2 ≤ 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by nlinarith
  have hNBound3 : 0 ≤ (2 + s) * N := mul_nonneg (by linarith) hN
  have hLAux2 : 0 ≤ (2 + s) * L := mul_nonneg (by linarith) hL
  have hsum : (c + 40 * (30 * ((t : ℝ) + 1)) ^ 2) * X = c * X + 40 * (30 * ((t : ℝ) + 1)) ^ 2 * X := by ring
  rw [hsum] at hlt
  refine ⟨by nlinarith, by linarith, ?_, by linarith⟩
  have hH : 0 ≤ h - (2 + s) * N - (2 + s) * L := by linarith
  have ha : 0 ≤ 1 / 2 - 2 * s / 15 := by linarith
  have k1_2 := mul_nonneg ha hH
  have k2 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 7 - 4 * s)) hN
  have hLower8 := mul_nonneg (mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ 5 - 4 * s)) hL
  nlinarith

theorem symbol_first_and_second (p : ℕ) [Fact p.Prime] {r : ℕ} (f : RelationIndex3 r) :
    symbol p 2 f.selectedLinearForm = ![symbol p 2 (X (.inl 0) : MvPolynomial (Constraint r) ℤ), symbol p 2 (X (.inl 1)),
      symbol p 2 (X (.inl 0) : MvPolynomial (Constraint r) ℤ) + symbol p 2 (X (.inl 1))] f.eventual_base_mem ∧
    symbol p 2 f.snd = ![symbol p 2 (X (.inl 1) : MvPolynomial (Constraint r) ℤ), symbol p 2 (X (.inl 0)),
      symbol p 2 (X (.inl 0))] f.eventual_base_mem := by
  simp only [RelationIndex3.selectedLinearForm, RelationIndex3.snd]
  generalize f.eventual_base_mem = j
  fin_cases j <;> simp [symbol]

theorem eval_witt_form_of_symbols (hFrob : EvaluationCompatibility) {p : ℕ} [Fact p.Prime] {ι : Type} (B A :
    MvPolynomial (Fin 2) (PrimeFieldClosure p))
    (z : ι → ResidueClosureWittVectors p) (i j : ι) :
    ev (PrimeFieldClosure p) (fun _ : ι => 2) z (wittForm B A (symbol p 2 (X i : MvPolynomial ι ℤ)) (symbol p 2 (X j))) =
      wittForm B A (z i) (z j) := by
  have hWitness := (hFrob p 2 0 ι Empty (fun e => e.elim) z (by norm_num)).2.1
  have c0 : ∀ l, ev (PrimeFieldClosure p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0) = (z l).coeff 0 :=
    fun l => by simpa using hWitness (X l) 0 (by norm_num)
  have c1 : ∀ l, ev (PrimeFieldClosure p) (fun _ : ι => 2) z ((symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1) = (z l).coeff 1 :=
    fun l => by simpa using hWitness (X l) 1 (by norm_num)
  have hae : ∀ (Q : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (x y : CombinationSystem p 2 ι),
      ev (PrimeFieldClosure p) (fun _ : ι => 2) z (aeval ![x, y] Q) =
        aeval ![ev (PrimeFieldClosure p) (fun _ : ι => 2) z x, ev (PrimeFieldClosure p) (fun _ : ι => 2) z y] Q := by
    intro Q x y
    have hf : (fun k => ev (PrimeFieldClosure p) (fun _ : ι => 2) z (![x, y] k)) =
        ![ev (PrimeFieldClosure p) (fun _ : ι => 2) z x, ev (PrimeFieldClosure p) (fun _ : ι => 2) z y] := by
      funext k
      fin_cases k <;> rfl
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
  simp only [wittForm, wittDeterminant, map_add, map_mul, map_sub, map_pow, hae, c0, c1]

end SlopeTwoFromArithmeticInputs

open SlopeTwoFromArithmeticInputs in
theorem slope_two_of_arithmetic_inputs : SlopeTwoFromArithmeticInputs := by
  intro hFrob hbase hcov hSmooth E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hr : 10 ≤ clippedFloor t := by simp only [clippedFloor]; omega
  have hThree : 3 ≤ representationSize (clippedFloor t) := three_le_representation_size _ (by omega)
  obtain ⟨a, b, hb⟩ := hbase F x hx0 hx1
  have hN := logarithmic_radical_nonneg x
  have hL := log_root_discriminant_nonneg F
  have hd : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (1 + Real.log (finrank ℚ F)) ^ E := pow_le_pow_right₀ hd hE
  have hcast : ((slopeTwoConstant C t : ℕ) : ℝ) =
      (C (representationSize (clippedFloor t)) (representationSize (clippedFloor t)) : ℝ) + 40 * ((clippedFloor t : ℕ) : ℝ) ^ 2 := by
    simp [slopeTwoConstant]
  rw [hcast] at hlt
  obtain ⟨h1, h2, h3, h4⟩ := terminal_bounds_of_height_violation t (StatementData.ht x)
      (StatementData.logarithmicRadical2 x) (logRootDiscriminant F) _ _ _ hN hL hd hX
    (Nat.cast_nonneg _) hlt
  have hFlat3 : taylorJetHeightBound 2 F = 320 * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F) := by
    simp only [taylorJetHeightBound]; norm_num
  have hZero15 : 0 ≤ taylorJetHeightBound 2 F := by rw [hFlat3]; positivity
  obtain ⟨c, hNormLtDiv, hcz, hadm⟩ := hcov F x _ a b (clippedFloor t) hr hb (by rw [hFlat3]; linarith) h2 h3
  have hTheta := base_height_parameter_nonneg hb
  obtain ⟨p, hp, σ, u, hu, hSigmaLeM, hIndexLeZ, hRealization⟩ := hC _ hThree F (Constraint (clippedFloor t))
      (RelationIndex3 (clippedFloor t)) (RelationIndex3 (clippedFloor t))
    (Fin 6 → Fin (power2 (clippedFloor t) * degreeBound14 (clippedFloor t) + 1)) _ c (a * b * (a + b))
    (card_constraint_le _ (by omega)) (le_trans (card_classes_le_card_constraints _) (card_constraint_le _ (by omega)))
    (le_trans (card_classes_le_card_constraints _) (card_constraint_le _ (by omega)))
    (by simp [Fintype.card_fun, representationSize]) le_rfl hb.eq.2
    (by
      rw [hNormLtDiv]
      have hK : (3 : ℝ) ≤ representationSize (clippedFloor t) := by exact_mod_cast hThree
      nlinarith [log_norm_triple_product_le hb])
    (by rw [hNormLtDiv]; linarith)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨B, A, hHalf2, hframe, hnz⟩ := hSmooth p hp2
  have hz : ∀ i : Fin 2, u ^ c.w (.inl i) * σ (c.z (.inl i)) = u * σ (![a, b] i) := fun i => by
    rw [(hcz i).1, (hcz i).2, pow_one]
  have hunit : IsUnit (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) * (u ^ c.w (.inl 1) * σ (c.z (.inl 1))) *
      (u ^ c.w (.inl 0) * σ (c.z (.inl 0)) + u ^ c.w (.inl 1) * σ (c.z (.inl 1)))) := by
    rw [hz 0, hz 1]
    have e : u * σ (![a, b] 0) * (u * σ (![a, b] 1)) * (u * σ (![a, b] 0) + u * σ (![a, b] 1)) =
        u ^ 3 * σ (a * b * (a + b)) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_add]; ring
    rw [e]
    exact (hu.pow 3).mul hSigmaLeM
  obtain ⟨i, hi⟩ := hnz _ _ hunit
  have hP : ∀ f : RelationIndex3 (clippedFloor t), wittForm (B i f.eventual_base_mem) (A i f.eventual_base_mem)
      (symbol p 2 f.selectedLinearForm) (symbol p 2 f.snd) =
      wittForm (B i 0) (A i 0) (symbol p 2 (X (.inl 0) : MvPolynomial (Constraint (clippedFloor t)) ℤ))
        (symbol p 2 (X (.inl 1))) := fun f => by
    obtain ⟨e1, e2⟩ := symbol_first_and_second p f
    rw [e1, e2]
    exact hframe _ _ _ i f.eventual_base_mem
  have hZeroTerm := hRealization _ (hadm p hIndexLeZ (B i) (A i) _ (fun v => hHalf2 i v) hP)
  rw [map_pow, eval_witt_form_of_symbols hFrob] at hZeroTerm
  exact hi (pow_eq_zero_iff (by simp [power2]; omega) |>.mp hZeroTerm)

end ArithmeticCore.Flat.ExplicitAbc
