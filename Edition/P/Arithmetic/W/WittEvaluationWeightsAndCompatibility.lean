/- Reading edition
Derives weight bounds for the first two Witt coefficients of integer polynomial
evaluations and proves that their universal formulas commute with specialization.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators

public section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ}

private theorem map_aeval_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {L : Type}
    (y : L → A) (F : MvPolynomial L ℤ) : f (aeval y F) = aeval (fun l => f (y l)) F :=
  comp_aeval_apply y f.toIntAlgHom F

private theorem aeval_coeff_congr_of_agree_first_two [Fact p.Prime] {S L : Type} [CommRing S]
    {y y' : L → WittVector p S}
    (h : ∀ l, ∀ i < 2, (y l).coeff i = (y' l).coeff i) (F : MvPolynomial L ℤ) {j : ℕ}
    (hj : j < 2) : (aeval y F).coeff j = (aeval y' F).coeff j := by
  have key : WittVector.truncate 2 (aeval y F) = WittVector.truncate 2 (aeval y' F) := by
    have hy : (fun l => WittVector.truncate 2 (y l)) = fun l => WittVector.truncate 2 (y' l) :=
      funext fun l => TruncatedWittVector.ext fun i => by
        simpa only [WittVector.coeff_truncate] using h l i i.2
    rw [map_aeval_int, map_aeval_int, hy]
  simpa only [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨j, hj⟩ : Fin 2)) key

private theorem prime_mul_carry_sum_eq_pow_add_pow_sub [hp : Fact p.Prime] {R : Type} [CommRing R] (a b : R) :
    (p : R) * ∑ i ∈ Finset.Ico 1 p, ((-((p.choose i : ℤ) / p) : ℤ) : R) * (a ^ i * b ^ (p - i)) =
      a ^ p + b ^ p - (a + b) ^ p := by
  have hPointwise : ∀ i ∈ Finset.Ico 1 p, (p : R) * (((-((p.choose i : ℤ) / p) : ℤ) : R) *
      (a ^ i * b ^ (p - i))) = -(a ^ i * b ^ (p - i) * p.choose i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hd : (p : ℤ) ∣ p.choose i := by
      exact_mod_cast hp.out.dvd_choose_self (by omega) hi.2
    have hc : (p : R) * (((p.choose i : ℤ) / p : ℤ) : R) = p.choose i := by
      exact_mod_cast congrArg (Int.cast (R := R)) (Int.mul_ediv_cancel' hd)
    rw [Int.cast_neg]
    linear_combination (-(a ^ i * b ^ (p - i))) * hc
  rw [Finset.mul_sum, Finset.sum_congr rfl hPointwise, add_pow, Finset.sum_range_succ,
    Finset.sum_range_eq_add_Ico _ hp.out.pos, Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, mul_one]
  ring

private theorem prime_cast_mvPolynomial_ne_zero2 [hp : Fact p.Prime] {σ : Type} : (p : MvPolynomial σ ℤ) ≠ 0 :=
  Nat.cast_ne_zero.2 hp.out.ne_zero

private theorem witt_add_coeff_one4 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : S) * (a.coeff 0 ^ i * b.coeff 0 ^ (p - i)) := by
  have h : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + ∑ i ∈ Finset.Ico 1 p,
      ((-((p.choose i : ℤ) / p) : ℤ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (X (0, 0) ^ i * X (1, 0) ^ (p - i)) := by
    have hW := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittAdd p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittAdd_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_cast_mvPolynomial_ne_zero2 (p := p))
    rw [mul_add, prime_mul_carry_sum_eq_pow_add_pow_sub]
    linear_combination hW
  rw [WittVector.add_coeff, h]
  simp [WittVector.peval, Function.uncurry]

private theorem witt_mul_coeff_one4 [Fact p.Prime] {S : Type} [CommRing S] (a b : WittVector p S) :
    (a * b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + a.coeff 1 * b.coeff 0 ^ p +
      p * (a.coeff 1 * b.coeff 1) := by
  have h : WittVector.wittMul p 1 = X (0, 0) ^ p * X (1, 1) + X (0, 1) * X (1, 0) ^ p +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * (X (0, 1) * X (1, 1)) := by
    have hW := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    change bind₁ (WittVector.wittMul p) _ = _ at hW
    simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right,
      rename_X, WittVector.wittMul_zero, map_natCast] at hW
    apply mul_left_cancel₀ (prime_cast_mvPolynomial_ne_zero2 (p := p))
    linear_combination hW
  rw [WittVector.mul_coeff, h]
  simp [WittVector.peval, Function.uncurry]

section degrees
variable {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private theorem mul_mem_weight_at_most2 {a b : CoordPolynomial K dep} {g g' : ℝ} (ha : a ∈ weightAtMost p dep K ω g)
    (hb : b ∈ weightAtMost p dep K ω g') : a * b ∈ weightAtMost p dep K ω (g + g') := by
  classical
  rw [weightAtMost, mem_restrictSupport_iff] at ha hb ⊢
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have hx' : indexWeight p ω x ≤ g := ha hx
  have hy' : indexWeight p ω y ≤ g' := hb hy
  change indexWeight p ω (x + y) ≤ g + g'
  rw [indexWeight, map_add]
  exact add_le_add hx' hy'

private theorem C_mem_weight_at_most2 (c : K) {g : ℝ} (hg : 0 ≤ g) : C c ∈ weightAtMost p dep K ω g := by
  classical
  rw [weightAtMost, mem_restrictSupport_iff]
  intro m hm
  have hm0 : m = 0 := by
    by_contra h
    exact mem_support_iff.1 hm (by rw [coeff_C, ite_eq_right_iff.2 fun h' => (h h'.symm).elim])
  subst hm0
  change indexWeight p ω 0 ≤ g
  rwa [indexWeight, map_zero]

private theorem X_mem_weight_at_most4 (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω
    (ω v.1.1 * coordWeight p v) := by
  classical
  rw [weightAtMost, mem_restrictSupport_iff, support_X]
  intro m hm
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hm
  subst hm
  change indexWeight p ω _ ≤ _
  simp [indexWeight, Finsupp.weight_apply]

private theorem pow_mem_weight_at_most {a : CoordPolynomial K dep} {g : ℝ} (ha : a ∈ weightAtMost p dep K ω g) (k : ℕ) :
    a ^ k ∈ weightAtMost p dep K ω (k * g) := by
  induction k with
  | zero => simpa using C_mem_weight_at_most2 (p := p) (dep := dep) (ω := ω) (1 : K) le_rfl
  | succ k ih =>
    rw [pow_succ]
    convert mul_mem_weight_at_most2 ih ha using 2
    push_cast
    ring

private def WittCoeffWeightBound (ω : ι → ℝ) (g : ℝ) (a : WittVector p (CoordPolynomial K dep)) : Prop :=
  a.coeff 0 ∈ weightAtMost p dep K ω (g / p) ∧ a.coeff 1 ∈ weightAtMost p dep K ω g

private theorem WittCoeffWeightBound.mono {g g' : ℝ} {a : WittVector p (CoordPolynomial K dep)}
    (ha : WittCoeffWeightBound ω g a) (h : g ≤ g') : WittCoeffWeightBound ω g' a := by
  have hmono : ∀ {c c' : ℝ}, c ≤ c' → weightAtMost p dep K ω c ≤ weightAtMost p dep K ω c' := fun hc =>
    restrictSupport_mono _ fun m hm => le_trans hm hc
  exact ⟨hmono (div_le_div_of_nonneg_right h (Nat.cast_nonneg p)) ha.1, hmono h ha.2⟩

variable [hp : Fact p.Prime]

private theorem witt_coeff_weight_bound_zero (g : ℝ) :
    WittCoeffWeightBound ω g (0 : WittVector p (CoordPolynomial K dep)) := by
  simp [WittCoeffWeightBound, WittVector.zero_coeff]

private theorem WittCoeffWeightBound.add {g : ℝ} {a b : WittVector p (CoordPolynomial K dep)}
    (ha : WittCoeffWeightBound ω g a) (hb : WittCoeffWeightBound ω g b) : WittCoeffWeightBound ω g (a + b) := by
  refine ⟨by simpa [WittVector.add_coeff_zero] using add_mem ha.1 hb.1, ?_⟩
  rw [witt_add_coeff_one4]
  refine add_mem (add_mem ha.2 hb.2) (Submodule.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ico] at hi
  rw [← zsmul_eq_mul]
  refine Submodule.smul_of_tower_mem _ _ ?_
  convert mul_mem_weight_at_most2 (pow_mem_weight_at_most ha.1 i) (pow_mem_weight_at_most hb.1 (p - i)) using 2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hi.2.le, mul_div_cancel₀ _ hp0]

private theorem WittCoeffWeightBound.mul {g g' : ℝ} {a b : WittVector p (CoordPolynomial K dep)}
    (ha : WittCoeffWeightBound ω g a) (hb : WittCoeffWeightBound ω g' b) :
    WittCoeffWeightBound ω (g + g') (a * b) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hPowBound8 : ∀ {c : ℝ} {x : CoordPolynomial K dep}, x ∈ weightAtMost p dep K ω (c / p) → x ^ p ∈ weightAtMost p dep K ω c :=
    fun hx => by simpa [mul_div_cancel₀ _ hp0] using pow_mem_weight_at_most hx p
  refine ⟨by simpa [WittVector.mul_coeff_zero, add_div] using mul_mem_weight_at_most2 ha.1 hb.1, ?_⟩
  rw [witt_mul_coeff_one4, ← nsmul_eq_mul]
  exact add_mem (add_mem (mul_mem_weight_at_most2 (hPowBound8 ha.1) hb.2) (mul_mem_weight_at_most2 ha.2 (hPowBound8 hb.1)))
    (Submodule.smul_of_tower_mem _ _ (mul_mem_weight_at_most2 ha.2 hb.2))

private theorem witt_coeff_weight_bound_intCast (c : ℤ) :
    WittCoeffWeightBound ω 0 (c : WittVector p (CoordPolynomial K dep)) := by
  have hc : ∀ j, (c : WittVector p (CoordPolynomial K dep)).coeff j = C ((c : WittVector p K).coeff j) := by
    intro j
    rw [← map_intCast (WittVector.map (p := p) (algebraMap K (CoordPolynomial K dep))), WittVector.map_coeff,
      algebraMap_eq]
  rw [WittCoeffWeightBound, hc, hc, zero_div]
  exact ⟨C_mem_weight_at_most2 _ le_rfl, C_mem_weight_at_most2 _ le_rfl⟩

private theorem WittCoeffWeightBound.pow {g : ℝ} {a : WittVector p (CoordPolynomial K dep)}
    (ha : WittCoeffWeightBound ω g a) (k : ℕ) : WittCoeffWeightBound ω (k * g) (a ^ k) := by
  induction k with
  | zero => simpa using witt_coeff_weight_bound_intCast (p := p) (ω := ω) (dep := dep) 1
  | succ k ih =>
    rw [pow_succ]
    convert ih.mul ha using 2
    push_cast
    ring

private theorem witt_coeff_weight_bound_prod {α : Type} (s : Finset α) (g : α → ℝ)
    (a : α → WittVector p (CoordPolynomial K dep)) (h : ∀ i ∈ s, WittCoeffWeightBound ω (g i) (a i)) :
    WittCoeffWeightBound ω (∑ i ∈ s, g i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_coeff_weight_bound_intCast (p := p) (ω := ω) (dep := dep) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

variable {K ι : Type} [Field K]

private theorem witt_variables_coeff_of_lt_two2 (l : ι) {j : ℕ} (hj : j < 2) :
    (wittVariables p (fun _ : ι => 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]

variable [hp : Fact p.Prime]

private theorem witt_variable_weight_bound (τ : ι → ℝ) (l : ι) :
    WittCoeffWeightBound τ (τ l) (wittVariables p (fun _ : ι => 2) K l) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · rw [witt_variables_coeff_of_lt_two2 l (j := 0) (by norm_num)]
    convert X_mem_weight_at_most4 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 0), by norm_num⟩
      using 2
    simp [coordWeight]
    field_simp
  · rw [witt_variables_coeff_of_lt_two2 l (j := 1) (by norm_num)]
    convert X_mem_weight_at_most4 (p := p) (K := K) (ω := τ) (dep := fun _ : ι => 2) ⟨(l, 1), by norm_num⟩
      using 2
    simp [coordWeight, hp0]

private theorem support_weight_le_degree_mul_bound (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t) (hτ : ∀ l, τ l ≤ t)
    (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) {m : ι →₀ ℕ} (hm : m ∈ f.support) :
    ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ c * t :=
  calc ∑ l ∈ m.support, (m l : ℝ) * τ l ≤ ∑ l ∈ m.support, (m l : ℝ) * t :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (Nat.cast_nonneg _)
    _ = (m.degree : ℝ) * t := by rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ c * t :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hm).trans hc) ht

private theorem witt_eval_weight_bound (τ : ι → ℝ) {c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hτ : ∀ l, τ l ≤ t) (f : MvPolynomial ι ℤ) (hc : f.totalDegree ≤ c) :
    WittCoeffWeightBound τ (c * t) (wittEvalPoly p K f) := by
  classical
  have key : ∀ m ∈ f.support, WittCoeffWeightBound τ (c * t)
      (aeval (wittVariables p (fun _ : ι => 2) K) (monomial m (f.coeff m))) := by
    intro m hm
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast]
    refine ((witt_coeff_weight_bound_intCast _).mul (witt_coeff_weight_bound_prod m.support _ _
      fun l _ => (witt_variable_weight_bound τ l).pow (m l))).mono ?_
    rw [zero_add]
    exact support_weight_le_degree_mul_bound τ ht hτ f hc hm
  have hf : wittEvalPoly p K f =
      ∑ m ∈ f.support, aeval (wittVariables p (fun _ : ι => 2) K) (monomial m (f.coeff m)) := by
    conv_lhs => rw [wittEvalPoly, as_sum f]
    exact map_sum _ _ _
  rw [hf]
  exact Finset.sum_induction _ _ (fun _ _ => WittCoeffWeightBound.add) (witt_coeff_weight_bound_zero _) key

theorem witt_eval_weight_and_compatibility : wittEvalProperties := by
  intro p _ K ι _ _ f
  refine ⟨fun c τ t hc ht hτ => witt_eval_weight_bound τ ht hτ f hc, ?_,
    fun S _ _ x j hj => ?_⟩
  · have hf := map_aeval_int (frobenius (CoordPolynomial K fun _ : ι => 2) p)
      (fun l => (wittVariables p (fun _ : ι => 2) K l).coeff 0) f
    have h0 := map_aeval_int (WittVector.constantCoeff (p := p) (R := CoordPolynomial K fun _ : ι => 2))
      (wittVariables p (fun _ : ι => 2) K) f
    simp only [frobenius_def, WittVector.constantCoeff_apply] at hf h0
    rw [wittEvalZeroPow, wittEvalPoly, h0, hf, wittFrobeniusSubstitution, ← algebraMap_int_eq, aeval_map_algebraMap]
    rw [show p ^ (2 - 1) = p by norm_num]
    congr 1
  · calc ev K (fun _ : ι => 2) x ((wittEvalPoly p K f).coeff j)
        = (WittVector.map (ev K (fun _ : ι => 2) x).toRingHom (wittEvalPoly p K f)).coeff j :=
          (WittVector.map_coeff _ _ _).symm
      _ = (aeval (fun l => WittVector.map (ev K (fun _ : ι => 2) x).toRingHom
            (wittVariables p (fun _ : ι => 2) K l)) f).coeff j := by rw [wittEvalPoly, map_aeval_int]
      _ = (aeval x f).coeff j := aeval_coeff_congr_of_agree_first_two (fun l i hi => by
            rw [WittVector.map_coeff, witt_variables_coeff_of_lt_two2 l hi]
            exact aeval_X (R := K) _ _) f hj

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
