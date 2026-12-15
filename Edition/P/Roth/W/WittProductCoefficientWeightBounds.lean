/- Reading edition
Bounds the weights of coefficients of Witt products and their differences from a variable,
and proves that removing a monomial factor preserves upper weight bounds.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

private theorem mem_weight_at_most_of_mem_weight_filtration {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : CoordPolynomial K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (weightFiltration p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ weightAtMost p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := (WittAuxiliary.mem_weightFiltration_iff.1 h) a ha
  rw [WittAuxiliary.weight_nat_cast (w := scaledCoordWeight p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : indicatorWeight2 (Finset.univ : Finset ι) = 1 := by funext l; simp [indicatorWeight2]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem witt_variables_has_witt_degree_bound {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => n) K n Finset.univ) 1 i (wittVariables p (fun _ :
        ι => n) K l) := by
  have h := genericWitt_degreeBound (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem witt_pow_mul_coeff_mem_weightAtMost {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((wittVariables p (fun _ : ι => n) K l) ^ e * wittVariables p (fun _ : ι => n) K l').coeff i ∈
      weightAtMost p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((witt_variables_has_witt_degree_bound (K := K) (p :=
      p) n l i).pow e).mul (witt_variables_has_witt_degree_bound (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_weight_at_most_of_mem_weight_filtration hx using 2
  push_cast; ring

theorem witt_sub_pow_mul_coeff_weightAtMost {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (wittVariables p (fun _ : ι => n) K l₀ - (wittVariables p (fun _ : ι => n) K l) ^ e * wittVariables p (fun _ : ι => n) K l').coeff i ∈
      weightAtMost p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((witt_variables_has_witt_degree_bound (K := K) (p :=
      p) n l i).pow e).mul (witt_variables_has_witt_degree_bound (K := K) (p := p) n l' i)
  have h0 := (witt_variables_has_witt_degree_bound (K := K) (p := p) n l₀ i).mono (WittAuxiliary.weightFiltration_monotone _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.neg2) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert mem_weight_at_most_of_mem_weight_filtration hx using 2
  push_cast; ring

theorem weightAtMost_of_monomial_mul {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : WittMultiIndex dep} {Q : CoordPolynomial K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := mem_weightAtMost_iff.1 h _ hab
  rw [multiIndexWeight_add (p := p)] at h1
  linarith [indexWeight_nonneg (p := p) hω a]

end ArithmeticCore.Roth2
