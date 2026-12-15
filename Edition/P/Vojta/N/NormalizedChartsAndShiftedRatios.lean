/- Reading edition
Dehomogenizes normalized block coordinates, proves tangency and quotient derivative
identities for shifted coordinate ratios, and bounds individual heights by the sum of
block heights.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.T.TupleHeightFromNormalizedBlocks
public import P.Arithmetic.S.SmallPolynomialClosure
public import P.Arithmetic.M.MultivariateDerivationChainRule

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.CenteredGaussianCombinations System
open Fintype (card)

namespace NormalizedSystemHeightBound

variable {S : System} (lead : S.B → S.σ)

def includeBoundaryVariables : S.GridBoundary lead ⊕ S.ν → S.σ ⊕ S.ν := Sum.map Subtype.val id

def normalizedVariable : S.σ ⊕ S.ν → MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ
  | .inl s => if h : lead (S.β (.inl s)) ≠ s then X (.inl ⟨s, h⟩) else 1
  | .inr j => X (.inr j)

theorem pderiv_dehomogenized_variable (m : S.GridBoundary lead ⊕ S.ν) (o : S.σ ⊕ S.ν) :
    pderiv m (normalizedVariable lead o) = if o = includeBoundaryVariables lead m then 1 else 0 := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [normalizedVariable, dite_eq_left_of_eq_true (eq_true h), pderiv_X, Pi.single_apply]
      rcases m with t | j <;> simp [includeBoundaryVariables, eq_comm, Subtype.ext_iff]
    · simp only [normalizedVariable, dite_eq_right_of_eq_false (eq_false h), pderiv_one]
      rcases m with t | j
      · have : s ≠ t.1 := fun e => t.2 (e ▸ not_not.mp h)
        simp [includeBoundaryVariables, this]
      · simp [includeBoundaryVariables]
  · simp only [normalizedVariable, pderiv_X, Pi.single_apply]
    rcases m with t | j' <;> simp [includeBoundaryVariables, eq_comm]

variable {lead}

theorem aeval_normalized_variable {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.isNormalized lead x) (o : S.σ ⊕ S.ν) :
    aeval (x ∘ includeBoundaryVariables lead) (normalizedVariable lead o) = x o := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp [normalizedVariable, h, includeBoundaryVariables]
    · have h1 := hn.2 s
      rw [not_not.mp h] at h1
      simp [normalizedVariable, h, h1]
  · simp [normalizedVariable, includeBoundaryVariables]

theorem aeval_dehomogenize_of_normalized {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.isNormalized lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) : aeval (x ∘ includeBoundaryVariables lead) (aeval (normalizedVariable lead) P) = aeval x P := by
  rw [← AlgHom.comp_apply, comp_aeval]
  rw [show (fun o => aeval (x ∘ includeBoundaryVariables lead) (normalizedVariable lead o)) = x from funext (aeval_normalized_variable hn)]

theorem aeval_pderiv_dehomogenize {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.isNormalized lead x)
    (P : MvPolynomial (S.σ ⊕ S.ν) ℤ) (m : S.GridBoundary lead ⊕ S.ν) :
    aeval (x ∘ includeBoundaryVariables lead) (pderiv m (aeval (normalizedVariable lead) P)) = aeval x (pderiv (includeBoundaryVariables lead m) P) := by
  have h : pderiv m (aeval (normalizedVariable lead) P) =
      ∑ o, aeval (normalizedVariable lead) (pderiv o P) * pderiv m (normalizedVariable lead o) := by
    convert ArithmeticCore.UniformSelection.PolyNorms.derivation_chain_rule _ _ (pderiv m) (normalizedVariable lead) P <;> congr
  rw [h]
  simp only [pderiv_dehomogenized_variable, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (includeBoundaryVariables lead m)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact aeval_dehomogenize_of_normalized hn _

theorem tangent_at_leading_coord_eq_zero {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.satisfiesStageHypotheses x v)
    (s : S.GridBoundary lead) {t : S.σ} (ht : lead (S.β (.inl t)) = t) : v s.1 (.inl t) = 0 := by
  rw [hyp.2.2.1 s.1 t, ite_eq_right_iff]
  rintro rfl
  exact absurd ht s.2

variable (lead) in
theorem sum_nonleading_eq_sum_of_vanishing {M : Type} [AddCommMonoid M] (f : S.σ ⊕ S.ν → M)
    (hf : ∀ t, lead (S.β (.inl t)) = t → f (.inl t) = 0) : ∑ m, f (includeBoundaryVariables lead m) = ∑ o, f o := by
  simp only [Fintype.sum_sum_type, includeBoundaryVariables, Sum.map_inl, Sum.map_inr, id]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun t => lead (S.β (.inl t)) ≠ t) (fun t => f (.inl t))
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (fun (t : {t // ¬lead (S.β (.inl t)) ≠ t}) _ => hf t.1 (not_not.mp t.2)), add_zero] at h
  exact h

theorem tangent_sum_dehomogenized_variable {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.satisfiesStageHypotheses x v)
    (s : S.GridBoundary lead) (o : S.σ ⊕ S.ν) :
    ∑ m, v s.1 (includeBoundaryVariables lead m) * aeval (x ∘ includeBoundaryVariables lead) (pderiv m (normalizedVariable lead o)) = v s.1 o := by
  simp only [pderiv_dehomogenized_variable, apply_ite (aeval _), map_one, map_zero, mul_ite, mul_one, mul_zero]
  rw [sum_nonleading_eq_sum_of_vanishing lead (fun o' => if o = o' then v s.1 o' else 0) fun t ht => by
    split_ifs <;> simp [tangent_at_leading_coord_eq_zero hyp s ht]]
  simp

variable (lead) in
def normalizedRelations2 (i : S.ν) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ := aeval (normalizedVariable lead) (S.ρ i)

theorem tangent_normalized_relations2 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.satisfiesStageHypotheses x v)
    (hn : S.isNormalized lead x) :
    IsTangentData (normalizedRelations2 lead) (x ∘ includeBoundaryVariables lead) fun s m => v s.1 (includeBoundaryVariables lead m) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [normalizedRelations2, aeval_dehomogenize_of_normalized hn]
    exact hyp.1 i
  · have h : (Matrix.of fun i j => aeval (x ∘ includeBoundaryVariables lead) (pderiv (.inr j) (normalizedRelations2 lead i))) =
        Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [Matrix.of_apply, normalizedRelations2, aeval_pderiv_dehomogenize hn]
      rfl
    rw [h]
    exact hyp.2.1
  · simp only [includeBoundaryVariables, Sum.map_inl]
    rw [hyp.2.2.1]
    simp [Subtype.ext_iff]
  · simp only [normalizedRelations2, aeval_pderiv_dehomogenize hn]
    rw [sum_nonleading_eq_sum_of_vanishing lead (fun o => v s.1 o * aeval x (pderiv o (S.ρ i))) fun t ht => by
      simp [tangent_at_leading_coord_eq_zero hyp s ht]]
    exact hyp.2.2.2 s.1 i

variable (S) in
abbrev ShiftedRatioIndex : Type := (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3

def shiftedRatio {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ShiftedRatioIndex S) : F :=
  x k.1 / x k.2.1 + ((k.2.2 : ℕ) : F)

variable (lead) in
open Classical in
def shiftedRatioNumerator {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ShiftedRatioIndex S) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then C ((k.2.2 : ℕ) : ℤ) else normalizedVariable lead k.1 + C ((k.2.2 : ℕ) : ℤ) * normalizedVariable lead k.2.1

variable (lead) in
open Classical in
def shiftedRatioDenominator2 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (k : ShiftedRatioIndex S) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ :=
  if x k.2.1 = 0 then 1 else normalizedVariable lead k.2.1

def shiftedRatioDerivative {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (s : S.GridBoundary lead)
    (k : ShiftedRatioIndex S) : F :=
  (v s.1 k.1 * x k.2.1 - x k.1 * v s.1 k.2.1) / x k.2.1 ^ 2

theorem shifted_ratio_denominator_spec {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} (hn : S.isNormalized lead x) (k : ShiftedRatioIndex S) :
    aeval (x ∘ includeBoundaryVariables lead) (shiftedRatioDenominator2 lead x k) ≠ 0 ∧
      aeval (x ∘ includeBoundaryVariables lead) (shiftedRatioDenominator2 lead x k) * shiftedRatio x k = aeval (x ∘ includeBoundaryVariables lead) (shiftedRatioNumerator lead x k) := by
  by_cases h : x k.2.1 = 0
  · simp [shiftedRatioDenominator2, shiftedRatioNumerator, shiftedRatio, h]
  · simp only [shiftedRatioDenominator2, shiftedRatioNumerator, shiftedRatio, h, ↓reduceIte, map_add, map_mul, aeval_C, aeval_normalized_variable hn]
    refine ⟨h, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
    field_simp

theorem shifted_ratio_derivative_identity {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.satisfiesStageHypotheses x v)
    (hn : S.isNormalized lead x) (s : S.GridBoundary lead) (k : ShiftedRatioIndex S) :
    aeval (x ∘ includeBoundaryVariables lead) (shiftedRatioDenominator2 lead x k) * shiftedRatioDerivative x v s k =
      ∑ m, v s.1 (includeBoundaryVariables lead m) * (aeval (x ∘ includeBoundaryVariables lead) (pderiv m (shiftedRatioNumerator lead x k)) -
        aeval (x ∘ includeBoundaryVariables lead) (pderiv m (shiftedRatioDenominator2 lead x k)) * shiftedRatio x k) := by
  by_cases h : x k.2.1 = 0
  · simp [shiftedRatioDenominator2, shiftedRatioNumerator, shiftedRatioDerivative, h]
  · have hA := tangent_sum_dehomogenized_variable hyp s k.1
    have hB := tangent_sum_dehomogenized_variable hyp s k.2.1
    simp only [shiftedRatioDenominator2, shiftedRatioNumerator, h, ↓reduceIte, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul, map_mul, aeval_C, aeval_normalized_variable hn]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have e2 : ∑ m, v s.1 (includeBoundaryVariables lead m) * (((k.2.2 : ℕ) : F) *
        aeval (x ∘ includeBoundaryVariables lead) (pderiv m (normalizedVariable lead k.2.1))) = ((k.2.2 : ℕ) : F) * v s.1 k.2.1 := by
      rw [← hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hSumDeriv : ∑ m, v s.1 (includeBoundaryVariables lead m) * (aeval (x ∘ includeBoundaryVariables lead) (pderiv m (normalizedVariable lead k.2.1)) *
        shiftedRatio x k) = v s.1 k.2.1 * shiftedRatio x k := by
      rw [← hB, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hA, e2, hSumDeriv]
    simp only [shiftedRatioDerivative, shiftedRatio]
    field_simp
    ring

variable (lead) in
def frameRatioIndex (k : S.Frame) (t : S.GridBoundary lead) : ShiftedRatioIndex S := (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)

theorem include_boundary_variables_injective : Function.Injective (includeBoundaryVariables lead) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

theorem bounded_mono116 {ι : Type} {a b : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure ι 2 a b P 0 le_rfl).1 h hab

theorem bounded_const_of_nat_abs_le_two {ι : Type} {c : ℤ} (hc : c.natAbs ≤ 2) : Bounded2 1 (C c : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_C c).trans_le (Nat.zero_le 1), ?_⟩
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (monomial 0 c) ≤ 2 ^ 1
  rw [ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_monomial]
  omega

theorem bounded_X {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨by simp, ?_⟩
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (monomial _ 1) ≤ 2 ^ 1
  rw [ArithmeticCore.UniformSelection.PolyNorms.coeff_l1_norm_monomial]
  omega

variable (lead) in
theorem bounded_dehomogenized_variable (o : S.σ ⊕ S.ν) : Bounded2 1 (normalizedVariable lead o) := by
  rcases o with s | j
  · by_cases h : lead (S.β (.inl s)) ≠ s
    · simp only [normalizedVariable, dite_eq_left_of_eq_true (eq_true h)]
      exact bounded_X _
    · simp only [normalizedVariable, dite_eq_right_of_eq_false (eq_false h)]
      exact bounded_const_of_nat_abs_le_two (c := 1) (by norm_num)
  · exact bounded_X _

theorem bounded_of_small_of_card_le {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B} {n : ℕ} {P : MvPolynomial ι ℤ}
    (hP : HeightFunctions.Small2 β n P) (hι : card ι ≤ n) : Bounded2 ((n + 1) ^ 2) P := by
  classical
  refine ⟨hP.2.1.trans (by nlinarith), ?_⟩
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ n := fun m hm i =>
    (ArithmeticCore.UniformSelection.PolyNorms.exponent_le_sum m i).trans ((le_totalDegree hm).trans hP.2.1)
  have hcard : P.support.card ≤ (n + 1) ^ n := by
    calc P.support.card ≤ (Finset.univ : Finset (ι → Fin (n + 1))).card := by
          refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) n, by omega⟩) ?_ ?_
          · intro a _
            exact Finset.mem_univ _
          · intro a ha b hb hab
            ext i
            have h := congrFun hab i
            simp only [Fin.mk.injEq] at h
            rwa [min_eq_left (hle a ha i), min_eq_left (hle b hb i)] at h
      _ = (n + 1) ^ card ι := by simp
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hι
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, n := Finset.sum_le_sum fun a _ => hP.2.2 a
    _ = P.support.card * n := by simp
    _ ≤ (n + 1) ^ n * (n + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (n + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ (n + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((n + 1) ^ 2) := by rw [← pow_mul, sq]

theorem coord_height_le_sum_block_heights {F : Type} [Field F] [NumberField F] (euler : IsCenteredGaussian) (hl : S.IsCompatibleLead lead)
    {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hyp : S.satisfiesStageHypotheses x v) (hn : S.isNormalized lead x)
    (o : S.σ ⊕ S.ν) : logHeight₁ (x o) ≤ ∑ b, blockLogHeight S.β x b := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  refine tuple_height_le_sum_block_heights (S.σ ⊕ S.ν) S.B F S.β x 1 ![1, x o] rfl ?_ ?_
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨o, rfl⟩
  · intro l hxl
    by_cases hs : ∃ s, S.β (.inl s) = S.β l
    · obtain ⟨s, hs⟩ := hs
      exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
    · push Not at hs
      exact absurd (euler S F x v hyp l hs) hxl

theorem le_growth17 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem add_self_and_mul_self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + b ≤ G b ∧ b * b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

theorem four_mul_succ_sq_le_add_two_pow_self (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : (m + 4) ^ 4 ≤ (m + 4) ^ (m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 * (m + 3) ^ 2 ≤ (m + 4) ^ 4 := by
      have a : 4 ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b : (m + 3) ^ 2 ≤ (m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have e : (m + 4) ^ 4 = (m + 4) ^ 2 * (m + 4) ^ 2 := by ring
      rw [e]
      calc 4 * (m + 3) ^ 2 ≤ 4 ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul (by norm_num) b
        _ ≤ (m + 4) ^ 2 * (m + 4) ^ 2 := Nat.mul_le_mul_right _ a
    simpa [add_assoc] using h2.trans h

theorem growth_triple_le_lift2 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  rw [show 99 = 96 + 3 from rfl, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (le_growth17 hG.1) 96 (G^[3] b)

theorem growth_twice_four_mul_succ_sq_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G (G (4 * (n + 1) ^ 2)) ≤ G' n := by
  have h : 4 * (n + 1) ^ 2 ≤ G n := (four_mul_succ_sq_le_add_two_pow_self n).trans (hG.1.2 n)
  exact (hG.1.1 (hG.1.1 h)).trans (growth_triple_le_lift2 hG n)

theorem growth_four_mul_succ_sq_add_mul_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n) (d : ℕ) :
    G (4 * (n + 1) ^ 2 + d) + G N * d ≤ G' (n + d) := by
  have hm : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
    (by nlinarith : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans
      ((four_mul_succ_sq_le_add_two_pow_self (n + d)).trans (hG.1.2 (n + d)))
  have h1 : G (4 * (n + 1) ^ 2 + d) ≤ G (G (n + d)) := hG.1.1 hm
  have h2 : G N * d ≤ G (n + d) * G (n + d) :=
    Nat.mul_le_mul (hG.1.1 (by omega)) ((by omega : d ≤ n + d).trans (le_growth17 hG.1 _))
  have h3 := (add_self_and_mul_self_le_growth hG.1 (G (n + d))).2
  have h4 := (add_self_and_mul_self_le_growth hG.1 (G (G (n + d)))).1
  exact (Nat.add_le_add h1 (h2.trans h3)).trans (h4.trans (growth_triple_le_lift2 hG _))

end NormalizedSystemHeightBound

open NormalizedSystemHeightBound in
theorem system_height_of_frame_bounds : SystemHeightOfFrameBounds := by
  intro euler G G' hG quot hLeadStep hLeadAux S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hCardLeN : card (S.GridBoundary lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ include_boundary_variables_injective).trans hn
  have hsize : card (S.GridBoundary lead ⊕ S.ν) + card (ShiftedRatioIndex S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (ShiftedRatioIndex S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ShiftedRatioIndex, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have hLeadProp : ∀ i, Bounded2 (4 * (n + 1) ^ 2) (normalizedRelations2 lead i) := fun i => by
    have h0 := bounded_of_small_of_card_le (hρ i) hn
    have h1 := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (normalizedVariable lead) h0
      (bounded_dehomogenized_variable lead)
    exact bounded_mono116 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2) (shiftedRatioNumerator lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2) (shiftedRatioDenominator2 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ) := bounded_const_of_nat_abs_le_two (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      exact ⟨bounded_mono116 hc (by omega), bounded_mono116 (bounded_const_of_nat_abs_le_two (c := 1) (by norm_num)) (by omega)⟩
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      have hm := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (bounded_dehomogenized_variable lead k.2.1)
      have ha := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (bounded_dehomogenized_variable lead k.1) hm
      exact ⟨bounded_mono116 ha (by omega), bounded_mono116 (bounded_dehomogenized_variable lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hab2⟩ := hLeadStep S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.GridBoundary lead) S.ν (ShiftedRatioIndex S) (normalizedRelations2 lead) (shiftedRatioNumerator lead x) (shiftedRatioDenominator2 lead x)
      hsize hLeadProp hentry F (x ∘ includeBoundaryVariables lead) (fun s m => v s.1 (includeBoundaryVariables lead m)) (shiftedRatio x) (shiftedRatioDerivative x v)
      (tangent_normalized_relations2 hyp hnx) (shifted_ratio_denominator_spec hnx) (shifted_ratio_derivative_identity hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (le_growth17 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := hLeadAux S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (growth_twice_four_mul_succ_sq_le_lift hG n), fun α => (hs.2.2 α).trans (growth_twice_four_mul_succ_sq_le_lift hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) ha hb
    have heq : placeLogSum (tangentLogMinor (shiftedRatio x) (shiftedRatioDerivative x v)) (fun I s => shiftedRatio x (I s))
        (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) =
        placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, blockLogHeight S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ includeBoundaryVariables lead) l) ≤ n * ∑ b, blockLogHeight S.β x b := by
      calc _ ≤ ∑ _l : S.GridBoundary lead ⊕ S.ν, ∑ b, blockLogHeight S.β x b :=
            Finset.sum_le_sum fun l _ => coord_height_le_sum_block_heights euler hl hyp hnx _
        _ = card (S.GridBoundary lead ⊕ S.ν) * ∑ b, blockLogHeight S.β x b := by simp
        _ ≤ n * ∑ b, blockLogHeight S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLeN) hT
    have hScaledSumLe : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, blockLogHeight S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, blockLogHeight S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
      apply Real.log_nonneg
      have h := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h
    have hc : ((G (4 * (n + 1) ^ 2 + finrank ℚ F) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤
        G' (n + finrank ℚ F) := by
      exact_mod_cast growth_four_mul_succ_sq_add_mul_le_lift hG hn (finrank ℚ F)
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hd : (finrank ℚ F : ℝ) ≤ finrank ℚ F * (1 + Real.log |(discr F : ℝ)|) := by
      nlinarith [(Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)]
    have hGNonneg : (0 : ℝ) ≤ G (card (S.σ ⊕ S.ν)) := Nat.cast_nonneg _
    have hMulDiscr := mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have hMulLeftLe := mul_le_mul_of_nonneg_left hd hGNonneg
    simp only [System.rhs]
    nlinarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
