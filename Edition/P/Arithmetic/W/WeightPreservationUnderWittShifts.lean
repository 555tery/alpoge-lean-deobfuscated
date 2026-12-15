/- Reading edition
Bounds the Witt addition carry and the auxiliary shift terms to show that shifting
preserves polynomial weight bounds under the extended weight function.
-/

module
public import P.Arithmetic.W.WittSeriesShiftAndReflection

public section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private def wittCoeffZeroHom (S : Type) [CommRing S] : WittVector p S →+* S where
  toFun x := x.coeff 0
  map_one' := WittVector.one_coeff_zero _ _
  map_mul' := WittVector.mul_coeff_zero
  map_zero' := by simp
  map_add' := WittVector.add_coeff_zero

private theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem prime_mul_carry_sum_eq_pow_sub {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have hPointwise : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast (Fact.out : p.Prime).dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl hPointwise, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ (Fact.out : p.Prime).pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem witt_add_coeff_one5 {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero :
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0)
    rw [mul_add, prime_mul_carry_sum_eq_pow_sub]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section weights
variable {K : Type} [Field K] {κ : Type} {dep : κ → ℕ} {ω : κ → ℝ}

private theorem mem_weight_at_most_of_le28 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem X_mem_weight_at_most4 (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω
    (ω v.1.1 * coordWeight p v) :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, indexWeight, Finsupp.weight_single, one_smul]

private theorem prod_pow_mem_weight_at_most {τ : Type} {f : τ → CoordPolynomial K dep} {w : τ → ℝ}
    (hf : ∀ i, f i ∈ weightAtMost p dep K ω (w i)) (e : τ → ℕ) (s : Finset τ) :
    ∏ i ∈ s, f i ^ e i ∈ weightAtMost p dep K ω (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf i) (e i)) ih

private theorem aeval_mem_weight_at_most4 {κ' : Type} {depPrime : κ' → ℕ} {ω' : κ' → ℝ}
    {g : CoordIndex dep → CoordPolynomial K depPrime} (hg : ∀ v, g v ∈ weightAtMost p depPrime K ω' (ω v.1.1 *
        coordWeight p v)) {Q : CoordPolynomial K dep}
    {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K ω γ) : aeval g Q ∈ weightAtMost p depPrime K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le28 ?_ (prod_pow_mem_weight_at_most hg a a.support))
  refine le_of_eq_of_le ?_ (mem_weightAtMost_iff.1 hQ a ha)
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum]

private theorem aeval_int_mem_of_support_weight_le {σ : Type} [Fintype σ] {g : σ → CoordPolynomial K dep} {w : σ → ℝ}
    (hg : ∀ e, g e ∈ weightAtMost p dep K ω (w e)) {f : MvPolynomial σ ℤ} {γ : ℝ}
    (hf : ∀ m ∈ f.support, ∑ e, (m e : ℝ) * w e ≤ γ) : aeval g f ∈ weightAtMost p dep K ω γ := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, eq_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (mem_weight_at_most_of_le28 (hf m hm) (prod_pow_mem_weight_at_most hg m Finset.univ)) _

private theorem carry_sum_mem_weightAtMost {u w : CoordPolynomial K dep} {b : ℝ} (hu : u ∈ weightAtMost p dep K ω b)
    (hw : w ∈ weightAtMost p dep K ω b) : ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : CoordPolynomial K dep) * (u ^ i * w ^ (p - i)) ∈
        weightAtMost p dep K ω (p * b) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← zsmul_eq_mul]
  refine zsmul_mem (mem_weight_at_most_of_le28 (le_of_eq ?_) (mul_mem_weightAtMost (pow_mem_weight_le hu i)
      (pow_mem_weight_le hw (p - i)))) _
  rw [Nat.cast_sub (Finset.mem_Ico.1 hi).2.le]
  ring

private theorem coordWeight_of_index_zero {v : CoordIndex fun _ : κ => 2} (hWitness : v.1.2 = 0) : coordWeight p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, hWitness, zero_add, pow_one]
  field_simp

private theorem coordWeight_of_index_one {v : CoordIndex fun _ : κ => 2} (hWitness : v.1.2 = 1) : coordWeight p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, hWitness]
  field_simp

private theorem witt_variable_coeff_mem_weightAtMost (v : CoordIndex fun _ : κ => 2) :
    (wittVariables p (fun _ : κ => 2) K v.1.1).coeff v.1.2 ∈ weightAtMost p _ K ω (ω v.1.1 * coordWeight p v) := by
  obtain ⟨⟨l, i⟩, hi⟩ := v
  have hi' : i < 2 := hi
  simp only [wittVariables, WittVector.coeff_mk, hi', dite_true]
  exact X_mem_weight_at_most4 _

end weights

section shift
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c : ℕ} {τ : ι → ℝ} {t₀ s : ℝ}

variable (κ) in
private def shiftWeights (τ : ι → ℝ) (c : ℕ) (t₀ s : ℝ) : ι ⊕ Option κ → ℝ :=
  Sum.elim τ fun e => e.elim s fun _ => -(2 * s + c * t₀)

private theorem shift_monomial_weight_nonpos (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀)
    {m : ι ⊕ Option κ →₀ ℕ} (hWitness : m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)))
    (hx : ∑ l, m (.inl l) ≤ c * ∑ i, m (.inr (some i))) :
    ∑ e, (m e : ℝ) * Sum.elim τ (fun e => e.elim s fun _ => -(2 * s + c * t₀)) e ≤ 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, ← Finset.sum_mul]
  have hτ' : ∑ l, (m (.inl l) : ℝ) * τ l ≤ (∑ l, (m (.inl l) : ℝ)) * t₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
  have hv' : (m (.inr none) : ℝ) ≤ 2 * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hWitness
  have hx' : ∑ l, (m (.inl l) : ℝ) ≤ c * ∑ i, (m (.inr (some i)) : ℝ) := by exact_mod_cast hx
  nlinarith [mul_le_mul_of_nonneg_right hx' ht, mul_le_mul_of_nonneg_right hv' hs]

variable (S : PolynomialShiftData ι κ c p) (K : Type) [Field K]

private theorem eta_coeff_zero_mem_weight_zero (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, τ l ≤ t₀) (l : ι) :
    (wittEvalPoly p K (S.η l)).coeff 0 ∈
      weightAtMost p _ K (shiftWeights κ τ c t₀ s) 0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change wittCoeffZeroHom _ (aeval _ (S.η l)) ∈ _
  rw [map_aeval_int]
  refine aeval_int_mem_of_support_weight_le (w := fun e => shiftWeights κ τ c t₀ s e / p)
    (fun e => ?_) fun m hm => ?_
  · have h := witt_variable_coeff_mem_weightAtMost (p := p) (K := K) (ω := shiftWeights κ τ c t₀ s)
      (Subtype.mk (e, 0) (by norm_num))
    rw [coordWeight_of_index_zero (p := p) (κ := ι ⊕ Option κ) (v := Subtype.mk (e, 0) (by norm_num)) rfl,
      mul_one_div] at h
    exact h
  · obtain ⟨-, hWitness, hx⟩ := S.support l m hm
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg (shift_monomial_weight_nonpos ht hs hτ hWitness hx) hp.le

private theorem shifted_coord_mem_weightAtMost (ht : 0 ≤ t₀) (hs : 0 ≤ s) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀)
    (v : CoordIndex fun _ : ι => 2) :
    (wittVariables p (fun _ : ι ⊕ Option κ => 2) K (.inl v.1.1) +
      WittVector.teichmuller p ((wittEvalPoly p K (S.η v.1.1)).coeff 0)).coeff v.1.2 ∈
        weightAtMost p _ K (shiftWeights κ τ c t₀ s) (τ v.1.1 * coordWeight p v) := by
  have hη := eta_coeff_zero_mem_weight_zero S K ht hs (fun l => (hτ l).2) v.1.1
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hl := (hτ l).1
  have hX : ∀ (i : ℕ) (hi : i < 2), (wittVariables p (fun _ : ι ⊕ Option κ => 2) K (.inl l)).coeff i ∈
      weightAtMost p _ K (shiftWeights κ τ c t₀ s)
        (τ l * coordWeight (dep := fun _ : ι => 2) p (Subtype.mk (l, i) hi)) := fun i hi => by
    have h := witt_variable_coeff_mem_weightAtMost (p := p) (K := K) (ω := shiftWeights κ τ c t₀ s)
      (Subtype.mk (Sum.inl l, i) hi)
    simp only [shiftWeights, Sum.elim_inl] at h
    exact h
  have hj : j < 2 := hj
  interval_cases j
  · rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    exact add_mem (hX 0 hj) (mem_weight_at_most_of_le28 (mul_nonneg hl (coord_weight_pos _).le) hη)
  · rw [witt_add_coeff_one5, WittVector.teichmuller_coeff_pos p _ 1 one_pos, add_zero,
      WittVector.teichmuller_coeff_zero]
    refine add_mem (hX 1 hj) (mem_weight_at_most_of_le28 (le_of_eq ?_) (carry_sum_mem_weightAtMost (hX 0 (by norm_num))
      (mem_weight_at_most_of_le28 (mul_nonneg hl (coord_weight_pos _).le) hη)))
    rw [coordWeight_of_index_zero (p := p) (κ := ι) (v := Subtype.mk (l, 0) (by norm_num)) rfl,
      coordWeight_of_index_one (p := p) (κ := ι) (v := Subtype.mk (l, 1) hj) rfl]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp

end shift

theorem shift_weight_bound : ShiftWeightBound := by
  intro ι κ _ _ c p _ S K _ _ τ t₀ s γ ht hs hτ A hA
  exact aeval_mem_weight_at_most4 (shifted_coord_mem_weightAtMost S K ht hs hτ) hA

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
