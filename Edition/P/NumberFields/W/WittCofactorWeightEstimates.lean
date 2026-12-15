/- Reading edition
Develops weighted coefficient bounds for Witt arithmetic, constructs truncated cofactor
multipliers under an inverse hypothesis, and bounds split binary forms and auxiliary
substitutions.
-/

import P.NumberFields.W.WittGraphMembershipCriteria

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open ArithmeticCore.SquarefreeHomogeneousForm (omittedFactorProduct)
open ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData (BoundedWittInverseNumerator WittArithmeticWeightBounds LowWeightTaylorWeightBound lowWeightTaylorSum frobeniusRootMatrix)

namespace RootTaylorWeightBounds

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def CoeffWeightBounded3 (ω : Constraint r → ℝ) (lam : ℝ) (x : WittVector p (CoordPolynomial K (auxVarDepth r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ weightAtMost p (auxVarDepth r m) K ω (lam * p ^ j / p ^ m)

theorem mem_weight_le_of_le {ω : Constraint r → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K (auxVarDepth r m)}
    (h : Q ∈ weightAtMost p (auxVarDepth r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ weightAtMost p (auxVarDepth r m) K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

theorem CoeffWeightBounded3.mono {ω : Constraint r → ℝ} {lam lamBig : ℝ} {x : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (h : CoeffWeightBounded3 p K r m ω lam x) (hle : lam ≤ lamBig) : CoeffWeightBounded3 p K r m ω lamBig x := fun j hj =>
  mem_weight_le_of_le (h j hj) (by gcongr)

variable {ω : Constraint r → ℝ}

theorem CoeffWeightBounded3.mul (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg5 : 0 ≤ mu) (hx : CoeffWeightBounded3 p K r m ω lam x) (hy : CoeffWeightBounded3 p K r m ω mu y) :
    CoeffWeightBounded3 p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (auxVarDepth r m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg5 hx hy j hj).1

theorem CoeffWeightBounded3.add (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg5 : 0 ≤ mu) (hx : CoeffWeightBounded3 p K r m ω lam x) (hy : CoeffWeightBounded3 p K r m ω mu y) :
    CoeffWeightBounded3 p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (auxVarDepth r m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg5 hx hy j hj).2.1

theorem CoeffWeightBounded3.sub2 (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (hLamLowerBound : 0 ≤ lam) (hMuNonneg5 : 0 ≤ mu) (hx : CoeffWeightBounded3 p K r m ω lam x) (hy : CoeffWeightBounded3 p K r m ω mu y) :
    CoeffWeightBounded3 p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (auxVarDepth r m) m ω hω).1 x y lam mu hLamLowerBound hMuNonneg5 hx hy j hj).2.2

theorem CoeffWeightBounded3.const (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    CoeffWeightBounded3 p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (auxVarDepth r m) m ω hω).2.2.1 c j

theorem CoeffWeightBounded3.wittVariables (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) (l : Constraint r) :
    CoeffWeightBounded3 p K r m ω (ω l) (wittVariables p (auxVarDepth r m) K l) :=
  (hW p K (auxVarDepth r m) m ω hω).2.2.2 l rfl

theorem CoeffWeightBounded3.teichmuller2 (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam)
    {c : CoordPolynomial K (auxVarDepth r m)}
    (hc : c ∈ weightAtMost p (auxVarDepth r m) K ω (lam / p ^ m)) :
        CoeffWeightBounded3 p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (auxVarDepth r m) m ω hω).2.1 c lam hLamLowerBound hc

omit [Fact p.Prime] in
theorem CoeffWeightBounded3.coeff_zero_poly {lam : ℝ} {x : WittVector p (CoordPolynomial K (auxVarDepth r m))}
    (h : CoeffWeightBounded3 p K r m ω lam x) :
    x.coeff 0 ∈ weightAtMost p (auxVarDepth r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem CoeffWeightBounded3.pow (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam)
    {x : WittVector p (CoordPolynomial K (auxVarDepth r m))} (hx : CoeffWeightBounded3 p K r m ω lam x) (n : ℕ) :
    CoeffWeightBounded3 p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := CoeffWeightBounded3.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) hLamLowerBound hx

theorem CoeffWeightBounded3.abelianProd (hW : WittArithmeticWeightBounds) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (CoordPolynomial K (auxVarDepth r m)))
    (hf : ∀ i ∈ s, CoeffWeightBounded3 p K r m ω lam (f i)) :
    CoeffWeightBounded3 p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := CoeffWeightBounded3.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω hLamLowerBound (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev betaZeroCoord : CoordIndex (auxVarDepth r m) := ⟨(Constraint.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def wittVectorsAvoidingBetaZero : Subring (WittVector p (CoordPolynomial K (auxVarDepth r m))) :=
  (WittVector.map (supported K {v : CoordIndex (auxVarDepth r m) | v ≠ betaZeroCoord r m}).val.toRingHom).range

theorem mem_avoiding_beta_zero_iff {x : WittVector p (CoordPolynomial K (auxVarDepth r m))} :
    x ∈ wittVectorsAvoidingBetaZero p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : CoordIndex (auxVarDepth r m) | v ≠ betaZeroCoord r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem beta_zero_not_mem_coeff_vars {x : WittVector p (CoordPolynomial K (auxVarDepth r m))} (hx : x ∈ wittVectorsAvoidingBetaZero p K r m)
    (j : ℕ) :
    betaZeroCoord r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (mem_avoiding_beta_zero_iff.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem map_const_mem_avoiding_beta_zero (c : WittVector p K) :
    WittVector.map (C : K →+* CoordPolynomial K (auxVarDepth r m)) c ∈ wittVectorsAvoidingBetaZero p K r m :=
  mem_avoiding_beta_zero_iff.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem witt_var_mem_avoiding_beta_zero {l : Constraint r} (hl : l ≠ Constraint.beta) :
    wittVariables p (auxVarDepth r m) K l ∈ wittVectorsAvoidingBetaZero p K r m :=
  mem_avoiding_beta_zero_iff.2 fun j => by
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : CoordIndex (auxVarDepth r m) => v.1.1) he)
    · exact zero_mem _

theorem teichmuller_mem_avoiding_beta_zero {c : CoordPolynomial K (auxVarDepth r m)}
    (hc : c ∈ supported K {v : CoordIndex (auxVarDepth r m) | v ≠ betaZeroCoord r m}) :
    WittVector.teichmuller p c ∈ wittVectorsAvoidingBetaZero p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem exists_stage_representative_of_log [CharP K p] (hInv : BoundedWittInverseNumerator) (y : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    ∃ w : WittVector p (CoordPolynomial K (auxVarDepth r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : Constraint r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → CoeffWeightBounded3 p K r m ω lam y →
        CoeffWeightBounded3 p K r m ω (m * lam) w) ∧
      (y ∈ wittVectorsAvoidingBetaZero p K r m → w ∈ wittVectorsAvoidingBetaZero p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (auxVarDepth r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam hLamLowerBound hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam hLamLowerBound hω hy j hj
  · intro hy
    refine mem_avoiding_beta_zero_iff.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvMem => ?_
      rintro rfl
      exact h3 (betaZeroCoord r m) (fun i _ => beta_zero_not_mem_coeff_vars hy i) j hj hvMem
    · exact zero_mem _

theorem evalAuxiliaryBinaryForm_factored {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar -
        WittVector.map C (θ u) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) := by
  simp [evalAuxiliaryBinaryForm, binaryWittVariables, eval₂_prod]

theorem eval_split_graph_relation_zero {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    evaluatedRelations p K r m (splitGraphRelations p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        wittVariables p (auxVarDepth r m) K Constraint.beta ^ r * wittVariables p (auxVarDepth r m) K Constraint.middleVar := by
  rw [evalAuxiliaryBinaryForm_factored]
  simp [evaluatedRelations, splitGraphRelations, auxiliaryPolynomialSystem, eval₂_prod]

theorem frobenius_lift_root_cofactor [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    wittFrobeniusSubstitution p (auxVarDepth r m) K (aeval ![X Constraint.denominatorVar, X Constraint.numeratorVar]
            (omittedFactorProduct (frobeniusRootMatrix p K m g₀) (fun w => frobeniusRootMatrix p K m (θ w)) v)) =
      (rootCofactor p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (CoordPolynomial K (auxVarDepth r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (CoordPolynomial K (auxVarDepth r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, rootCofactor, map_mul, map_prod]
  simp [omittedFactorProduct, frobeniusRootMatrix, iterateFrobenius_def, wittFrobeniusSubstitution, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (CoordPolynomial K (auxVarDepth r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : Constraint r → ℝ}

theorem binary_weight_bound_nonneg (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ binaryWeightBound q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem first_weight_le_binary_bound : τ Constraint.denominatorVar ≤ binaryWeightBound q r τ := le_max_left _ _

theorem second_weight_le_binary_bound : τ Constraint.numeratorVar ≤ binaryWeightBound q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem beta_term_weight_le_binary_bound_mul (hq : 1 ≤ q) :
    r * τ Constraint.beta + τ Constraint.middleVar ≤ q * binaryWeightBound q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ Constraint.beta + τ Constraint.middleVar) / q ≤ binaryWeightBound q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem linear_factor_coeff_height_bound (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    CoeffWeightBounded3 p K r m τ (binaryWeightBound q r τ) (wittVariables p (auxVarDepth r m) K Constraint.numeratorVar -
      WittVector.map C θ * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) := by
  have h := (CoeffWeightBounded3.wittVariables (p := p) (K := K) (m := m) hW hτ Constraint.numeratorVar).sub2 hW hτ (hτ _)
    (by simpa using hτ Constraint.denominatorVar) ((CoeffWeightBounded3.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (CoeffWeightBounded3.wittVariables hW hτ Constraint.denominatorVar))
  refine h.mono (max_le second_weight_le_binary_bound ?_)
  simpa using first_weight_le_binary_bound

theorem root_cofactor_coeff_height_bound (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    CoeffWeightBounded3 p K r m τ (((q : ℝ) - 1) * binaryWeightBound q r τ) (rootCofactor p K r m g₀ θ v) := by
  have hχ := binary_weight_bound_nonneg (q := q) hτ
  have h := (CoeffWeightBounded3.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffWeightBounded3.abelianProd hW hτ hχ (Finset.univ.erase v) _ fun u _ => linear_factor_coeff_height_bound hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem split_form_coeff_height_bound (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ)
        (evalAuxiliaryBinaryForm p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := binary_weight_bound_nonneg (q := q) hτ
  have h := (CoeffWeightBounded3.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (CoeffWeightBounded3.abelianProd hW hτ hχ Finset.univ _ fun u _ => linear_factor_coeff_height_bound hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [evalAuxiliaryBinaryForm_factored]
  exact h

theorem scaled_beta_term_coeff_height_bound (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ)
      (WittVector.map C c * wittVariables p (auxVarDepth r m) K Constraint.beta ^ r * wittVariables p
          (auxVarDepth r m) K Constraint.middleVar) := by
  have hb : 0 ≤ (r : ℝ) * τ Constraint.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((CoeffWeightBounded3.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((CoeffWeightBounded3.wittVariables hW hτ Constraint.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (CoeffWeightBounded3.wittVariables hW hτ Constraint.middleVar)
  exact h.mono (by linarith [beta_term_weight_le_binary_bound_mul (τ := τ) hq])

theorem scaled_relation_zero_height_bound (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ)
      (WittVector.map C c * evaluatedRelations p K r m (splitGraphRelations p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * binaryWeightBound q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (binary_weight_bound_nonneg hτ)
  have hb : 0 ≤ (r : ℝ) * τ Constraint.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [eval_split_graph_relation_zero, ← map_pow]
  have h1 := (CoeffWeightBounded3.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (split_form_coeff_height_bound hW hτ g₀ θ)
  have h2 := ((CoeffWeightBounded3.wittVariables (p := p) (K := K) (m := m) hW hτ Constraint.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (CoeffWeightBounded3.wittVariables hW hτ Constraint.middleVar)
  have h3 := h1.sub2 hW hτ (by linarith) (by linarith [hτ Constraint.middleVar]) h2
  have h4 := (CoeffWeightBounded3.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (beta_term_weight_le_binary_bound_mul hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : Constraint r → ℝ}

theorem root_taylor_input_weight_bounds (hW : WittArithmeticWeightBounds) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (CoordPolynomial K (auxVarDepth r m))} (θ : WittVector p K)
    (hy : CoeffWeightBounded3 p K r m τ (((q : ℝ) - 1) * binaryWeightBound q r τ) y)
    (hw : CoeffWeightBounded3 p K r m τ (m * (((q : ℝ) - 1) * binaryWeightBound q r τ)) w)
    (hY : CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ) Y)
    (hDataZ : CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ weightAtMost p (auxVarDepth r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * binaryWeightBound q r τ) / p ^ m) ∧
    CoeffWeightBounded3 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) ∧
    CoeffWeightBounded3 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar) +
        Y * w) ∧
    CoeffWeightBounded3 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ) (Z * w) := by
  have hχ : 0 ≤ binaryWeightBound q r τ := binary_weight_bound_nonneg hτ
  have hqLower : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * binaryWeightBound q r τ := mul_nonneg hqLower hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * binaryWeightBound q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * binaryWeightBound q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * binaryWeightBound q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ weightAtMost p (auxVarDepth r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * binaryWeightBound q r τ) / p ^ m) := by
    have := pow_mem_weight_le hy.coeff_zero_poly (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (CoeffWeightBounded3.teichmuller2 hW hτ h1 hc).mul hW hτ h1 (hτ _) (CoeffWeightBounded3.wittVariables hW hτ Constraint.denominatorVar)
  have hL' : CoeffWeightBounded3 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar) :=
    hL.mono (by nlinarith [first_weight_le_binary_bound (q := q) (τ := τ)])
  have hProd := hY.mul hW hτ h3 h2 hw
  have hMulBound31 := hDataZ.mul hW hτ h3 h2 hw
  have hConstMul := (CoeffWeightBounded3.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, hMulBound31.mono (le_of_eq (by ring))⟩
  refine (hConstMul.add hW hτ (by linarith) (by linarith) hProd).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem scaled_root_taylor_sum_weight_bound (hW : WittArithmeticWeightBounds) (auxBound11 : LowWeightTaylorWeightBound) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (CoordPolynomial K (auxVarDepth r m))} (θ : WittVector p K)
    (hy : CoeffWeightBounded3 p K r m τ (((q : ℝ) - 1) * binaryWeightBound q r τ) y)
    (hw : CoeffWeightBounded3 p K r m τ (m * (((q : ℝ) - 1) * binaryWeightBound q r τ)) w)
    (hY : CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ) Y)
    (hDataZ : CoeffWeightBounded3 p K r m τ (q * binaryWeightBound q r τ) Z)
    (P : CoordPolynomial K (constantDepth 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ weightAtMost p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        lowWeightTaylorSum p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p
                (auxVarDepth r m) K Constraint.denominatorVar) +
              Y * w]
          ![0, Z * w] ∈
      weightAtMost p (auxVarDepth r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * binaryWeightBound q r τ) := by
  obtain ⟨hc, hL, hx1, hMulBound31⟩ := root_taylor_input_weight_bounds hW hτ hq θ hy hw hY hDataZ
  have hχ : 0 ≤ binaryWeightBound q r τ := binary_weight_bound_nonneg hτ
  have hqLower : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ := mul_nonneg (by nlinarith) hχ
  have hWittEval := auxBound11 p K (auxVarDepth r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p (auxVarDepth r m) K Constraint.denominatorVar,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * wittVariables p
          (auxVarDepth r m) K Constraint.denominatorVar) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine mem_weight_le_of_le (mul_mem_weightAtMost (pow_mem_weight_le hc (p ^ m * D - N₀)) hWittEval) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * binaryWeightBound q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * binaryWeightBound q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * binaryWeightBound q r τ * (N₀ / p ^ m)) =
        binaryWeightBound q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, hMulBound31 j hj⟩

end Root

end RootTaylorWeightBounds
end ArithmeticCore.NumberFields.CoordDual.MonicPolynomialData
