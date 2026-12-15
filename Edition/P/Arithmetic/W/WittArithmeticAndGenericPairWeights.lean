/- Reading edition
Uses weighted homogeneity of Witt operation polynomials to bound coefficients under
arithmetic and develops separate degree estimates for relation and tail variables in a
generic pair.
-/

import P.Arithmetic.W.WittEvaluationWeightsAndScaling
import P.Arithmetic.W.WeightedHomogeneityOfWittOperations

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittArithmeticWeightBounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_weight_le_of_le {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem C_mem_weight_at_most_zero2 (c : K) : (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : CoordIndex dep => ω v.1.1 * coordWeight p v)).le
  · exact absurd rfl ha

theorem prod_pow_mem_weight_at_most {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ weightAtMost p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C_mem_weight_at_most_zero2 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact mul_mem_weightAtMost (pow_mem_weight_le (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aeval_mem_weight_at_most_of_support {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → CoordPolynomial K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ weightAtMost p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ weightAtMost p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (mem_weight_le_of_le (hP a ha) (prod_pow_mem_weight_at_most _ _ _ _ fun v hWitness => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hWitness⟩

theorem weight_nat_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem binary_peval_mem_weight_at_most (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (CoordPolynomial K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightAtMost p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightAtMost p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ weightAtMost p dep K ω γ := by
  refine aeval_mem_weight_at_most_of_support φ _ _ γ (fun v hWitness => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ hWitness)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem weighted_sum_eq_prime_power_weight (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight p δ ε) a : ℝ) := by
  rw [weight_nat_cast]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight]
  push_cast
  ring

theorem witt_sub_weighted_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.weighted_homogeneous_of_witt_bind p
      (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.renamed_witt_polynomial_weighted_homogeneous p 1 1 0 n
    have h1 := ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.renamed_witt_polynomial_weighted_homogeneous p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem normalized_weight_le_max_scale (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.wittPairWeight p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := weighted_sum_eq_prime_power_weight (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem witt_mul_coeff_mem_weight_at_most (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoordPolynomial K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightAtMost p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightAtMost p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ weightAtMost p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine binary_peval_mem_weight_at_most m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := weighted_sum_eq_prime_power_weight (p := p) 1 0 a
  have e1 := weighted_sum_eq_prime_power_weight (p := p) 0 1 a
  rw [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.witt_mul_weighted_homogeneous p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.witt_mul_weighted_homogeneous p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem witt_add_coeff_mem_weight_at_most (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoordPolynomial K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightAtMost p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightAtMost p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact binary_peval_mem_weight_at_most m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    normalized_weight_le_max_scale m j a (ArithmeticCore.UniformSelection.ExplicitInequalities2.Loc.is_weighted_homogeneous_witt_add p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem witt_sub_coeff_mem_weight_at_most (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoordPolynomial K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ weightAtMost p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ weightAtMost p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ weightAtMost p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact binary_peval_mem_weight_at_most m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    normalized_weight_le_max_scale m j a (witt_sub_weighted_homogeneous j (mem_support_iff.1 ha)) lam mu

theorem teichmuller_coeff_mem_weight_at_most (m : ℕ) (c : CoordPolynomial K dep) (lam : ℝ) (hc : c ∈ weightAtMost p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ weightAtMost p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem witt_map_const_coeff_mem_weight_zero (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* CoordPolynomial K dep) c).coeff j ∈ weightAtMost p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact C_mem_weight_at_most_zero2 _

theorem X_mem_weight_at_most3 (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω
    (ω v.1.1 * coordWeight p v) := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [indexWeight, Finsupp.weight_apply]

theorem witt_variable_coeff_mem_weight_at_most (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (wittVariables p dep K l).coeff j ∈ weightAtMost p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (wittVariables p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : CoordPolynomial K dep) := by
    simp only [wittVariables, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine mem_weight_le_of_le (le_of_eq ?_) (X_mem_weight_at_most3 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WittArithmeticWeightBounds

open WittArithmeticWeightBounds in
theorem witt_arithmetic_weight_bounds : WittArithmeticWeightBounds := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨witt_mul_coeff_mem_weight_at_most m j hj x y lam mu hx hy, witt_add_coeff_mem_weight_at_most m j hj x y lam mu hx hy,
        witt_sub_coeff_mem_weight_at_most m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => teichmuller_coeff_mem_weight_at_most m c lam hc j,
    fun c j => witt_map_const_coeff_mem_weight_zero c j,
    fun l hl j hj => witt_variable_coeff_mem_weight_at_most m l hl j hj⟩

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end

section

noncomputable section
namespace ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination
    ArithmeticCore.SquarefreeHomogeneousForm

namespace LowWeightTaylorRemainderBound

section slotGradingFiltration
variable {σ K : Type} [CommRing K]

def weightedDegreeFiltration2 (w : σ → ℕ) : WittAuxiliary.Filtration2 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end slotGradingFiltration

theorem pow_mem_filtration4 {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prod_mem_filtration4 {S τ : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]

theorem one_mem_weight_at_most_zero16 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem mem_weight_le_of_le {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (h : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prod_mem_weightAtMost3 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → CoordPolynomial K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weightAtMost p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weightAtMost p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero16 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mul_mem_weightAtMost (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem index_weight_one_eq_sum_of_constant_depth {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) (a : WittMultiIndex dep) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coordWeight, hCoordinateDependence, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem ev_monomial_mem_weight_at_most2 {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hx : ∀ v : CoordIndex dep, (x v.1.1).coeff v.1.2 ∈ weightAtMost p depPrime K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : WittMultiIndex dep) : ev K dep x (monomial a 1) ∈ weightAtMost p depPrime K ω' (Λ * indexWeight p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, index_weight_one_eq_sum_of_constant_depth hCoordinateDependence, Finset.mul_sum]
  refine prod_mem_weightAtMost3 _ _ _ fun v _ => ?_
  convert pow_mem_weight_le (hx v) (a v) using 2
  ring

theorem ev_mem_degreeSubmodule {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hx : ∀ v : CoordIndex dep, (x v.1.1).coeff v.1.2 ∈ weightAtMost p depPrime K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 γ) : ev K dep x Q ∈ weightAtMost p depPrime K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (mem_weight_le_of_le (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (ev_monomial_mem_weight_at_most2 hCoordinateDependence x hx a))

end degrees

section Lemmas2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev AuxVar3 : Type := CoordIndex (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def auxVarWeight : AuxVar3 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def tailVarWeight : AuxVar3 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def genericRhoWitt (j₀ : Fin 5) : WittVector p (MvPolynomial (AuxVar3 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def genericTailWitt : WittVector p (MvPolynomial (AuxVar3 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def genericPair (c' : WittVector p K) (j₀ : Fin 5) : CoordinateFamily p (Fin 2) (MvPolynomial (AuxVar3 m) K) :=
  ![0, WittVector.map C c' * genericRhoWitt p K m j₀ * genericTailWitt p K m]

def auxEvalHom (r : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K))
    (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    MvPolynomial (AuxVar3 m) K →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  aeval (Sum.elim (fun v => (evaluatedRelations p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem C_mem_filtration_zero {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weightedDegreeFiltration2 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem X_mem_filtration_weight {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weightedDegreeFiltration2 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem genericPair_hasWittDegreeBound {w : AuxVar3 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (hKappaBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 w) 1 m (genericPair p K m c' j₀ l) := by
  have hc : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact C_mem_filtration_zero w _
  have hr : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) a m (genericRhoWitt p K m j₀) := fun j hj => by
    simp only [genericRhoWitt, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact X_mem_filtration_weight w _
  have hw : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) b m (genericTailWitt p K m) := fun j hj => by
    simp only [genericTailWitt, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hKappaBound j]
    exact X_mem_filtration_weight w _
  fin_cases l
  · exact WittAuxiliary.HasWittDegreeBound.topPath
  · exact ((hc.mul hr).mul hw).of_eq2 (by rw [zero_add, hab])

end Lemmas2

section auxEvalHom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem ev_genericPair_monomial_homogeneous {w' : AuxVar3 m → ℕ}
    (hPush : ∀ l, WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w') 1 m (genericPair p K m c' j₀ l))
    (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1) ∈
      (weightedDegreeFiltration2 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_filtration4 _ _ _ _ fun v _ => pow_mem_filtration4 _ (hPush v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem generic_pair_support_weight_bound {w' : AuxVar3 m → ℕ} (hPush : ∀ l,
    WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w') 1 m (genericPair p K m c' j₀ l))
    (I : WittMultiIndex (constantDepth 2 (m + 1))) {d : AuxVar3 m →₀ ℕ}
    (hd : d ∈ (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = indexWeight p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ev_genericPair_monomial_homogeneous hPush I d hd)
  push_cast at h
  rw [h, index_weight_one_eq_sum_of_constant_depth (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end auxEvalHom

section pairing_radical_bound
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

def leftExponent (d : AuxVar3 m →₀ ℕ) : WittMultiIndex (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem indexWeight_leftExponent_eq (d : AuxVar3 m →₀ ℕ) :
    indexWeight p 1 (leftExponent d) = (Finsupp.weight (auxVarWeight p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [index_weight_one_eq_sum_of_constant_depth (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hWitness => by rw [Finsupp.notMem_support_iff.1 hWitness, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [leftExponent, auxVarWeight, Finset.sum_div, mul_div_assoc]

end pairing_radical_bound

end LowWeightTaylorRemainderBound

end ArithmeticCore.SquarefreeHomogeneousForm.MonicPolynomialData

end

end
