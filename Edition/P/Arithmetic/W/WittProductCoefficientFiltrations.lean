/- Reading edition
Combines coefficientwise weight bounds and exact homogeneity to place each Witt product
coefficient in a product of evaluated and bounded weight submodules.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

section Weights3
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem one_mem_weightAtMost_zero (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [WittAuxiliary.WeightedBounds.eq_zero_of_mem_support_C ha]
    simp [indexWeight]

theorem C_mem_exact_weight_zero2 (ω : ι → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 :=
  mem_exactWeight_iff.2 fun a ha => by
    rw [WittAuxiliary.WeightedBounds.eq_zero_of_mem_support_C ha]
    simp [indexWeight]

theorem X_mem_exactWeight [Nontrivial K] (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ exactWeight p dep K 1 (coordWeight p v) :=
  mem_exactWeight_iff.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [indexWeight, Finsupp.weight_single]

theorem coeff_X_mem_weight_at_most_zero {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (CoordPolynomial K dep)).coeff a ∈ weightAtMost p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact one_mem_weightAtMost_zero ω
  · exact zero_mem _

variable (p K dep) in
def coeffwiseWeightAtMost (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (CoordPolynomial K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ weightAtMost p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (CoordPolynomial K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem mem_coeffwise_weight_at_most {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (CoordPolynomial K dep)} :
    P ∈ coeffwiseWeightAtMost p K dep σ ω t ↔ ∀ a, P.coeff a ∈ weightAtMost p dep K ω t := Iff.rfl

variable (p K dep) in
def coeffwiseFiltration2 (σ : Type) (ω : ι → ℝ) (c : ℝ) : WittAuxiliary.Filtration2 (MvPolynomial σ (CoordPolynomial K dep)) where
  F k := coeffwiseWeightAtMost p K dep σ ω (c * k)
  one := mem_coeffwise_weight_at_most.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using one_mem_weightAtMost_zero (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine mem_coeffwise_weight_at_most.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := mul_mem_weightAtMost (mem_coeffwise_weight_at_most.1 hP b.1) (mem_coeffwise_weight_at_most.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def exactWeightFiltration (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial R dep) where
  F k := (exactWeight p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact C_mem_exact_weight_zero2 1 1
  mul := by
    intro x y P Q hP hQ
    have h := weightedHomog_mul_mem ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem mem_exact_weight_filtration {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : CoordPolynomial R dep} :
    P ∈ (exactWeightFiltration p R dep c).F k ↔ P ∈ exactWeight p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end Weights3

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem witt_variable_coeffwise_degree_zero (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration2 p K dep (CoordIndex fun _ : κ => N) ω c) 0 m (wittVariables p (fun _ : κ => N) (CoordPolynomial K dep) i) := by
  intro k _
  refine mem_coeffwise_weight_at_most.2 fun a => ?_
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs
  · simpa using coeff_X_mem_weight_at_most_zero (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (CoordIndex fun _ : κ => N) (CoordPolynomial K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem witt_variable_exact_degree_one [Nontrivial K] (N m : ℕ) (i : κ) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (wittVariables p (fun _ : κ => N) K i) := by
  intro k _
  rw [mem_exact_weight_filtration]
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · have e : coordWeight (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [coordWeight]; push_cast; ring
    rw [← e]
    exact X_mem_exactWeight _
  · exact zero_mem _

theorem map_C_exact_degree_zero {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    WittAuxiliary.HasWittDegreeBound (exactWeightFiltration p R dep c) 0 m (WittVector.map (C : R →+* CoordPolynomial R dep) Z) := by
  intro k _
  rw [mem_exact_weight_filtration, WittVector.map_coeff]
  simpa using C_mem_exact_weight_zero2 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem map_C_coeffwise_degree_one (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (JetCoeffIndex K (m + 1) ι))
    (hDataZ : ∀ k < m + 1, Z.coeff k ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration2 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : JetCoeffIndex K (m + 1) ι →+* MvPolynomial σ (JetCoeffIndex K (m + 1) ι)) Z) := by
  intro k hk
  refine mem_coeffwise_weight_at_most.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact hDataZ k (by omega)
  · exact zero_mem _

theorem eval_mem_exact_image_mul_weight {n : ℕ} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : CoordPolynomial (JetCoeffIndex K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ weightAtMost p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ exactWeight p (fun _ : κ => n) (JetCoeffIndex K n ι) 1 w) :
    MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      positiveFilteredSpan p K n w r * weightAtMost p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, mem_exactWeight_iff.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact mem_exactWeight_iff.1 h2 a ha
  · show MvPolynomial.aeval (fun v : CoordIndex (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem coeff_mul_eq_eval {m : ℕ} (r : CoordinateFamily p κ (JetCoeffIndex K (m + 1) ι)) (i : κ) (Z : WittVector p (JetCoeffIndex K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((wittVariables p (fun _ : κ => m + 1) (JetCoeffIndex K (m + 1) ι) i *
        WittVector.map (C : JetCoeffIndex K (m + 1) ι →+* CoordPolynomial (JetCoeffIndex K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have hDataZ : WittVector.map (MvPolynomial.eval fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : JetCoeffIndex K (m + 1) ι →+* CoordPolynomial (JetCoeffIndex K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (wittVariables p (fun _ : κ => m + 1) (JetCoeffIndex K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : CoordIndex fun _ : κ => m + 1) : CoordPolynomial (JetCoeffIndex K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : CoordIndex (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : CoordIndex fun _ : κ => m + 1)).symm
  rw [hDataZ]
  refine WittAuxiliary.truncate_eq_iff_coeff.1 ?_ j hj
  rw [map_mul, map_mul, WittAuxiliary.truncate_eq_iff_coeff.2 hY]

end Evaluation

theorem witt_product_coeff_bound : HasWittProductCoeffBound := by
  intro p _ K _ _ n ι κ r i Z ω γ hDataZ j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (witt_variable_coeffwise_degree_zero (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (map_C_coeffwise_degree_one m (CoordIndex fun _ : κ => m + 1) ω γ Z hDataZ) j hj'
  have h2 := (witt_variable_exact_degree_one (p := p) (K := JetCoeffIndex K (m + 1) ι) (m + 1) m i).mul
    (map_C_exact_degree_zero (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [coeff_mul_eq_eval r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [mem_exact_weight_filtration, e2] at h2
  have hApplied := mem_coeffwise_weight_at_most.1 h1
  rw [e1] at hApplied
  exact eval_mem_exact_image_mul_weight r ω _ _ _ hApplied h2

end ArithmeticCore.UniformSelection.IsSplitGadget
