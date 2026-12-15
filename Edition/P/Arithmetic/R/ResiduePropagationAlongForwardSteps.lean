/- Reading edition
Establishes ultrametric closure of small elements, shows residues of scaled elements
propagate along forward steps of a complex, and builds the growth function for the
eventual base.
-/

import P.Arithmetic.A.AdmissibleScaleResidueTransport
import P.Arithmetic.P.PairedFamilyMaximumPrinciple

noncomputable section
namespace ArithmeticCore.GaussNorm.WellFormed
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm
    ArithmeticCore.GaussNorm.AlgebraicOrbits ArithmeticCore.GaussNorm.ComplexDegreeBound ArithmeticCore.GaussNorm.hKDLeW
    ArithmeticCore.GaussNorm.consequencesOfThetaComparison

variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

variable [IsUltrametricDist K] [IsAlgClosed K] {base : Set F} {pairing_radical_bound : (F → F) → Set F}
  {C : Complex 2 K F D base pairing_radical_bound} {equalHalvesIndicator : (F → F) → F} {t : F} {k : ℕ} {θ : ℝ}

theorem base_val_lt_one_of_scaled_diff (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) (hF :
    StructuralData C equalHalvesIndicator t k θ) (hθ : θ < 0) (hPos12 : t ≠ 0)
    {m : F} (hm : m = 1 ∨ m = t) {z : C.V} {d : (C.S z).Dir}
    (hI : (C.S z).w d m = max 1 ((C.S z).w d t)) (hz : ¬ isGaussVertex C t z ∨ size2 ((C.S z).projectedUnitValuation t) =
        0) (d' : (C.S z).Dir) :
    (C.S z).projectedUnitValuation ((equalHalvesIndicator ((C.S z).δ d') - equalHalvesIndicator (C.S z).δ0) / m ^ k) < 1 := by
  by_cases h0 : equalHalvesIndicator ((C.S z).δ d') - equalHalvesIndicator (C.S z).δ0 = 0
  · rw [h0, zero_div, map_zero]; exact zero_lt_one
  have cl := hF.cl z d'
  rcases cl with c | c
  · exact absurd ((Valuation.zero_iff _).1 c) h0
  have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, hPos12]
  have n := (Valuation.ne_zero_iff (C.S z).projectedUnitValuation).2 (div_ne_zero h0 (pow_ne_zero k m0))
  refine lt_one_of_dim_neg9 n ?_
  rcases hz with hz | hz
  · rw [(dim_and_order_div_pow_eq C hN k hPos12 h0 hm hz hI).1]; unfold adjustedDim; linarith
  · have ofFunction : (C.S z).projectedUnitValuation t ≠ 0 := (Valuation.ne_zero_iff _).2 hPos12
    have lm : size2 ((C.S z).projectedUnitValuation m) = 0 := by
      rcases hm with rfl | rfl
      · rw [map_one, dim_one15]
      · exact hz
    rw [dim_div_pow k ((Valuation.ne_zero_iff _).2 h0) ((Valuation.ne_zero_iff _).2 m0)]
    rw [hz, max_self, mul_zero, add_zero] at c
    rw [lm, mul_zero, sub_zero]; linarith

theorem val_sub_lt_one2 {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a - b) < 1 :=
  lt_of_le_of_lt (w.map_sub a b) (max_lt ha hb)
theorem val_add_lt_one {w : Valuation F Γ} {a b : F} (ha : w a < 1) (hb : w b < 1) : w (a + b) < 1 :=
  lt_of_le_of_lt (w.map_add a b) (max_lt ha hb)

theorem residue_propagates_forward_step (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) (hF :
    StructuralData C equalHalvesIndicator t k θ) (hθ : θ < 0) (hPos12 : t ≠ 0) (htBound5 : t ∈ base)
    {m : F} (hm : m = 1 ∨ m = t) (hTMul2 : ∀ δ, equalHalvesIndicator δ / m ^ k ∈ pairing_radical_bound δ) (hb : ∀ z,
        vertexScore C equalHalvesIndicator t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ pairing_radical_bound ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1)
    {c : K} (hc : ‖c‖ ≤ 1) {e1 e2 : Σ x, (C.S x).Dir} (hs : DirectionStep C t e1 e2)
    (hI : (C.S e1.1).w e1.2 m = max 1 ((C.S e1.1).w e1.2 t))
    (hWitness : (C.S e1.1).w e1.2 (equalHalvesIndicator ((C.S e1.1).δ e1.2) / m ^ k - ι c) < 1) :
    (C.S e2.1).w e2.2 (equalHalvesIndicator ((C.S e2.1).δ e2.2) / m ^ k - ι c) < 1 := by
  cases hs with
  | edge he =>
    have hDeltaEq : (C.S e1.1).δ e1.2 = (C.S e2.1).δ e2.2 := (C.edge _ _ he).1
    rw [← hDeltaEq]
    refine hlast _ _ he _ (hTMul2 _) c ?_ hWitness
    rw [show equalHalvesIndicator ((C.S e1.1).δ e1.2) / m ^ k = (equalHalvesIndicator ((C.S e1.1).δ e1.2) / m ^ k - ι c) + ι c by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hWitness.le (direction_const_le_one_of_norm_le_one _ (hN _) hc _))
  | @permutePairing z d d' hz =>
    dsimp only at hI hWitness ⊢
    have small : ∀ d1 d2, (C.S z).w d2 ((equalHalvesIndicator ((C.S z).δ d1) - equalHalvesIndicator (C.S z).δ0) /
        m ^ k) < 1 := fun d1 d2 =>
      dir_lt_one_of_base_lt_one (S := C.S z) d2 (base_val_lt_one_of_scaled_diff hN hF hθ hPos12 hm hI (Or.inl hz) d1)
    have hqBound : (C.S z).w d (equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c) < 1 := by
      rw [show equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c = (equalHalvesIndicator ((C.S z).δ d) / m ^ k - ι c) -
        (equalHalvesIndicator ((C.S z).δ d) - equalHalvesIndicator (C.S z).δ0) / m ^ k by ring]
      exact val_sub_lt_one2 hWitness (small d d)
    have key : ∀ d2, (C.S z).w d2 (equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c) < 1 := by
      by_cases hStepAux5 : equalHalvesIndicator (C.S z).δ0 = 0
      · rw [hStepAux5, zero_div, zero_sub, Valuation.map_neg] at hqBound
        intro d2; rw [hStepAux5, zero_div, zero_sub, Valuation.map_neg]; exact direction_const_lt_one_of_lt_one _ hqBound d2
      have sh := dim_and_order_div_pow_eq C hN k hPos12 hStepAux5 hm hz hI
      have hp : adjustedDim (C.S z) (equalHalvesIndicator (C.S z).δ0) t k ≤ 0 := by
        have := hb z; unfold vertexScore at this; rwa [if_neg hStepAux5] at this
      have m0 : m ≠ 0 := by rcases hm with rfl | rfl; exacts [one_ne_zero, hPos12]
      have placeBelow : ∀ (v : Valuation F Γ), v (equalHalvesIndicator (C.S z).δ0 / m ^ k) ≠ 0 := fun v =>
        (Valuation.ne_zero_iff _).2 (div_ne_zero hStepAux5 (pow_ne_zero _ m0))
      rcases hp.lt_or_eq with hp | hp
      · have hFirstProduct : (C.S z).projectedUnitValuation (equalHalvesIndicator (C.S z).δ0 / m ^ k) < 1 :=
          lt_one_of_dim_neg9 (placeBelow _) (by rw [sh.1]; exact hp)
        have cd : (C.S z).w d (ι c) < 1 := by
          rw [show ι c = equalHalvesIndicator (C.S z).δ0 / m ^ k - (equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c) by ring]
          exact val_sub_lt_one2 (dir_lt_one_of_base_lt_one (S := C.S z) d hFirstProduct) hqBound
        exact fun d2 => val_sub_lt_one2 (dir_lt_one_of_base_lt_one (S := C.S z) d2 hFirstProduct)
            (direction_const_lt_one_of_lt_one _ cd d2)
      · have hns : ¬ ((C.S z).projectedUnitValuation t = 1 ∧ ∀ c : K, ¬ (C.S z).projectedUnitValuation (t - ι c) < 1) := fun ⟨a, b⟩ =>
          hz (mem_centered_of_sub_not_lt_one2 _ (hN z) a b)
        have hFlat3 : size2 ((C.S z).projectedUnitValuation t) = 0 → ∀ d, secondaryOrder ((C.S z).w d t) = 0 := fun h0 d => by
          rw [flat (C.S z) hPos12 hns h0 d, valuation_order_one5]
        have hFixedPair : vertexScore C equalHalvesIndicator t k θ z = 0 := by unfold vertexScore; rw [if_neg hStepAux5, hp]
        have zero := (movement_zero_and_score_eq_at_max hF hPos12 htBound5 hFlat3 (by rw [hFixedPair]; exact hθ)
            (fun z' => by rw [hFixedPair]; exact hb z')).1
        obtain ⟨c', hc'⟩ := (C.S z).regular (equalHalvesIndicator (C.S z).δ0 / m ^ k) fun d'' =>
          le_one_of_dim_nonpos_of_order_nonneg (placeBelow _) (by rw [(C.S z).size, sh.1, hp]) (by rw [sh.2 d'', zero d''])
        have cd : (C.S z).w d (ι c' - ι c) < 1 := by
          rw [show ι c' - ι c = (equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c) - (equalHalvesIndicator (C.S z).δ0 /
              m ^ k - ι c') by ring]
          exact val_sub_lt_one2 hqBound (dir_lt_one_of_base_lt_one (S := C.S z) d hc')
        rw [← map_sub] at cd
        intro d2
        rw [show equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c = (equalHalvesIndicator (C.S z).δ0 / m ^ k -
            ι c') + ι (c' - c) by rw [map_sub]; ring]
        exact val_add_lt_one (dir_lt_one_of_base_lt_one (S := C.S z) d2 hc') (direction_const_lt_one_of_lt_one _ cd d2)
    rw [show equalHalvesIndicator ((C.S z).δ d') / m ^ k - ι c = (equalHalvesIndicator (C.S z).δ0 / m ^ k - ι c) +
      (equalHalvesIndicator ((C.S z).δ d') - equalHalvesIndicator (C.S z).δ0) / m ^ k by ring]
    exact val_add_lt_one (key d') (small d' d')

theorem growthFunction_of_grading (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) (hc : ∀ x,
    DiophantineExamples.HasAdaptedDerivativeParameter (C.S x) ∅)
    (hcov : ∀ w ∈ gaussValuations K t, ∃ x, (C.S x).projectedUnitValuation.IsEquiv w) (x0 : {x // isGaussVertex C t x})
    (hF : StructuralData C equalHalvesIndicator t k θ) (hθ : θ < 0) (hPos12 : t ≠ 0) (htBound5 : t ∈ base)
    (hT1 : ∀ δ, equalHalvesIndicator δ / 1 ^ k ∈ pairing_radical_bound δ) (hTLeT : ∀ δ, equalHalvesIndicator δ /
        t ^ k ∈ pairing_radical_bound δ) (hb : ∀ z, vertexScore C equalHalvesIndicator t k θ z ≤ 0)
    (hlast : ∀ e e', C.Edge e e' → ∀ g ∈ pairing_radical_bound ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
      (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1) :
    (AlgebraicOrbits.gaussFrame hc hcov x0).Good k fun x => equalHalvesIndicator (C.S x.1).δ0 := by
  refine ⟨fun x d => direction_bound_of_score_nonpos hF hθ hPos12 htBound5 hb x.2 d, fun e e' he m hm hI => ?_⟩
  have hm' : m = 1 ∨ m = t := by simpa using hm
  have hTMul2 : ∀ δ, equalHalvesIndicator δ / m ^ k ∈ pairing_radical_bound δ := by rcases hm' with rfl | rfl; exacts [hT1, hTLeT]
  have hTLeSq : ∀ δ, t ∈ pairing_radical_bound δ ∧ t⁻¹ ∈ pairing_radical_bound δ := fun δ => ⟨(hF.tm δ).2.1, (hF.tm δ).2.2⟩
  obtain ⟨x, d⟩ := e
  obtain ⟨x', d'⟩ := e'
  change (C.S x.1).w d m = max 1 ((C.S x.1).w d t) at hI
  change Relation.TransGen (DirectionStep C t) ⟨x.1, d⟩ ⟨x'.1, d'⟩ at he
  change (C.S x'.1).w d' m = max 1 ((C.S x'.1).w d' t) ∧ ∃ c : K,
    (C.S x.1).w d (equalHalvesIndicator (C.S x.1).δ0 / m ^ k - ι c) < 1 ∧ (C.S x'.1).w d' (equalHalvesIndicator
        (C.S x'.1).δ0 / m ^ k - ι c) < 1
  have m0 : m ≠ 0 := by rcases hm' with rfl | rfl; exacts [one_ne_zero, hPos12]
  have combinedGeneratorSystem : (C.S x.1).w d m ≠ 0 := (Valuation.ne_zero_iff _).2 m0
  have start : (C.S x.1).w d (equalHalvesIndicator (C.S x.1).δ0 / m ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 combinedGeneratorSystem) _), hI]
    exact direction_bound_of_score_nonpos hF hθ hPos12 htBound5 hb x.2 d
  obtain ⟨c, hcSpec⟩ := (C.S x.1).value d _ start
  have hc1 : ‖c‖ ≤ 1 := by
    refine norm_le_one_of_dir_val_le_one _ (hN _) (d := d) ?_
    rw [show ι c = equalHalvesIndicator (C.S x.1).δ0 / m ^ k - (equalHalvesIndicator (C.S x.1).δ0 / m ^ k - ι c) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le start hcSpec.le)
  have relativeMass : ∀ y : {x // isGaussVertex C t x}, size2 ((C.S y.1).projectedUnitValuation t) = 0 :=
      fun y => by rw [gauss_value_parameter y.2, dim_one15]
  refine ⟨?_, c, hcSpec, ?_⟩
  · exact transGen_preserves (fun a b h hh => maxIndicator_propagates C hN hPos12 hTLeSq hm' h hh) he hI
  · have P : ∀ a b : Σ x, (C.S x).Dir, DirectionStep C t a b →
        ((C.S a.1).w a.2 m = max 1 ((C.S a.1).w a.2 t) ∧ (C.S a.1).w a.2 (equalHalvesIndicator ((C.S a.1).δ a.2) / m ^ k - ι c) < 1) →
        ((C.S b.1).w b.2 m = max 1 ((C.S b.1).w b.2 t) ∧ (C.S b.1).w b.2 (equalHalvesIndicator ((C.S b.1).δ b.2) / m ^ k - ι c) < 1) :=
      fun a b h hh => ⟨maxIndicator_propagates C hN hPos12 hTLeSq hm' h hh.1,
          residue_propagates_forward_step hN hF hθ hPos12 htBound5 hm' hTMul2 hb hlast hc1 h hh.1 hh.2⟩
    have s0 : (C.S x.1).w d (equalHalvesIndicator ((C.S x.1).δ d) / m ^ k - ι c) < 1 := by
      rw [show equalHalvesIndicator ((C.S x.1).δ d) / m ^ k - ι c = (equalHalvesIndicator (C.S x.1).δ0 / m ^ k - ι c) +
        (equalHalvesIndicator ((C.S x.1).δ d) - equalHalvesIndicator (C.S x.1).δ0) / m ^ k by ring]
      exact val_add_lt_one hcSpec (dir_lt_one_of_base_lt_one (S :=
          C.S x.1) d (base_val_lt_one_of_scaled_diff hN hF hθ hPos12 hm' hI (Or.inr (relativeMass x)) d))
    obtain ⟨hI', hv'⟩ := transGen_preserves P he ⟨hI, s0⟩
    dsimp only at hI' hv'
    rw [show equalHalvesIndicator (C.S x'.1).δ0 / m ^ k - ι c = (equalHalvesIndicator ((C.S x'.1).δ d') / m ^ k - ι c) -
      (equalHalvesIndicator ((C.S x'.1).δ d') - equalHalvesIndicator (C.S x'.1).δ0) / m ^ k by ring]
    exact val_sub_lt_one2 hv' (dir_lt_one_of_base_lt_one (S :=
        C.S x'.1) d' (base_val_lt_one_of_scaled_diff hN hF hθ hPos12 hm' hI' (Or.inr (relativeMass x')) d'))

end ArithmeticCore.GaussNorm.WellFormed
