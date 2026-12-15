/- Reading edition
Defines submodules spanned by monomials in symbol coefficients with weight constraints and
a p-scaled version, proving monotonicity, multiplicativity, power bounds, and that first
coefficients of powers stay in the span.
-/

import P.Arithmetic.W.WittCoefficientFormulas

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : CombinationSystem p 2 ι}

theorem weight_at_most_mono14 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ ≤ weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ' :=
  fun _ hQ a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem aeval_homogeneous_mem_pow {N : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι)} {F :
    MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem one_mem_weight_at_most_zero9 (ω : ι → ℝ) : (1 : CombinationSystem p 2 ι) ∈ weightAtMost p _ (PrimeFieldClosure p) ω 0 := by
  simpa using pow_mem_weight_le (zero_mem (weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω 0)) 0

theorem weightAtMost_pow_le (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω c ^ δ ≤ weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (one_mem_weight_at_most_zero9 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightAtMost (ih h) h'

variable (p w g m o) in
def monomialWeightSpan (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weightAtMost p _ _ 1 D ⊓ weightAtMost p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def scaledWeightSpan (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι) :=
  monomialWeightSpan p w g m o (D / p) (E / p) fun v => V v / p

theorem weightSpan_le_nat (k : ℕ) : monomialWeightSpan p w g m o k E V ≤ weightedProductSpan p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun hWitness =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le hWitness le_rfl))

theorem mem_weightSpan_mono (hx : x ∈ monomialWeightSpan p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ monomialWeightSpan p w g m o D' E' V' := by
  refine (show monomialWeightSpan p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun hWitness => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (hWitness v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (weight_at_most_mono14 hD) (weight_at_most_mono14 (by linarith)) hy)

theorem mul_mem_weightSpan (hx : x ∈ monomialWeightSpan p w g m o D E V) (hy : y ∈ monomialWeightSpan p w g m o D' E' V') :
    x * y ∈ monomialWeightSpan p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show monomialWeightSpan p w g m o D E V * monomialWeightSpan p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [monomialWeightSpan, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun hWitness => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [hWitness v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨mul_mem_weightAtMost hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine weight_at_most_mono14 (le_of_eq ?_) (mul_mem_weightAtMost hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem mem_weightSpan_of_weights (hD : 0 ≤ D) (h : x ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D) (h' :
    x ∈ weightAtMost p _ (PrimeFieldClosure p) (fun l => (w l : ℝ)) E) :
    x ∈ monomialWeightSpan p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem weightSpan_pow_le (δ : ℕ) : monomialWeightSpan p w g m o D E V ^ δ ≤ monomialWeightSpan p w g m o (δ *
    D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (mem_weightSpan_of_weights le_rfl (one_mem_weight_at_most_zero9 _)
      (one_mem_weight_at_most_zero9 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightSpan (ih h) h'

theorem pow_mem_weightSpan (hx : x ∈ monomialWeightSpan p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ monomialWeightSpan p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  weightSpan_pow_le δ (Submodule.pow_mem_pow _ hx δ)

theorem mem_scaledWeightSpan_mono (hx : x ∈ scaledWeightSpan p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ scaledWeightSpan p w g m o D' E' V' :=
  mem_weightSpan_mono hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem mul_mem_add_bounds (hx : x ∈ scaledWeightSpan p w g m o D E V) (hy : y ∈ scaledWeightSpan p w g m o D' E' V') :
    x * y ∈ scaledWeightSpan p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [scaledWeightSpan, add_div] using mul_mem_weightSpan hx hy

theorem pow_mem_scaledWeightSpan (hx : x ∈ scaledWeightSpan p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ scaledWeightSpan p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [scaledWeightSpan, mul_div_assoc] using pow_mem_weightSpan hx δ

theorem scaledWeightSpan_pow_p_le : scaledWeightSpan p w g m o D E V ^ p ≤ monomialWeightSpan p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [scaledWeightSpan, mul_div_cancel₀ _ hp] using
    weightSpan_pow_le (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem lift_mem_C (hx : x ∈ scaledWeightSpan p w g m o D E V) : x ^ p ∈ monomialWeightSpan p w g m o D E V :=
  scaledWeightSpan_pow_p_le (Submodule.pow_mem_pow _ hx p)

theorem symbol_coeff_zero_mem (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ scaledWeightSpan p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨weight_at_most_mono14 (by positivity) (one_mem_weight_at_most_zero9 _),
        weight_at_most_mono14 (by simp [Pi.single_apply]) (one_mem_weight_at_most_zero9 _)⟩
  simp [Pi.single_apply, pow_ite]

theorem symbol_X_coeff_weights (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ weightAtMost p _ (PrimeFieldClosure p) ω (ω l) := by
  have hX : ∀ (v : CoordIndex fun _ : ι => 2) {c : ℝ}, coordWeight p v = c → (X v : CombinationSystem p 2 ι) ∈
      weightAtMost p _ (PrimeFieldClosure p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using x_pow_mem_weight_at_most (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (coord_weight_eq_one_div_of_index_zero _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (coordWeight_of_index_one2 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [symbol_X_coeff_zero, symbol_X_coeff_one]
  exact ⟨h₀, h₁⟩

theorem symbol_x_coeff_mem (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ scaledWeightSpan p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ monomialWeightSpan p w g m o 1 (w l) fun _ => 0 :=
  ⟨mem_weightSpan_mono (mem_weightSpan_of_weights (D := 1 / p) (by positivity) (symbol_X_coeff_weights 1 l).1
      (symbol_X_coeff_weights (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    mem_weightSpan_of_weights zero_le_one (symbol_X_coeff_weights 1 l).2 (symbol_X_coeff_weights (fun l => (w l : ℝ)) l).2⟩

theorem pow_coeff_one_mem_weightSpan (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2) {z : WittVector p (CombinationSystem p 2 ι)}
    (h₀ : z.coeff 0 ∈ scaledWeightSpan p w g m o 1 E V) (h₁ : z.coeff 1 ∈ monomialWeightSpan p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ monomialWeightSpan p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [pow_succ_coeff_one hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (mem_weightSpan_mono (mul_mem_weightSpan (pow_mem_weightSpan (lift_mem_C h₀) k) h₁) ?_ ?_ fun v =>
        ?_) _ <;> push_cast <;> linarith

end ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound
