/- Reading edition
Splits monomials by Witt coordinate family and uses product coefficient divisibility to
reduce sufficiently weighted terms modulo factor system relations.
-/

module
public import P.Roth.W.WittAddMonomialWeightSpan
public import P.Roth.W.WittProductCoefficientWeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section params2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K]

private theorem witt_variables_coeff_of_lt2 {n : ℕ} (l : ι) {j : ℕ} (h : j < n) :
    (wittVariables p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), h⟩ : CoordIndex fun _ : ι => n) := by
  simp only [wittVariables, WittVector.coeff_mk, dif_pos h]
  rfl

private theorem ev_coord_eq_coeff {S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : CoordinateFamily p ι S) (l : ι) {j : ℕ} (h : j < n) :
    ev K (fun _ : ι => n) z (X (⟨(l, j), h⟩ : CoordIndex fun _ : ι => n)) = (z l).coeff j :=
  aeval_X _ _

private theorem X_mem_exact_weight_one {dep : ι → ℕ} (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈
    exactWeight p dep K 1 (coordWeight p v) := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), indexWeight, Finsupp.weight_single]
  simp

private theorem prod_mem_weight_at_most_one {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → CoordPolynomial K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtMost p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weightAtMost p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [indexWeight]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem prod_mem_exact_weight_one {dep : ι → ℕ} {β : Type} (s : Finset β) (f : β → CoordPolynomial K dep) (γ : β → ℝ)
    (h : ∀ i ∈ s, f i ∈ exactWeight p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ exactWeight p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    refine mem_exactWeight_iff.2 fun a ha => ?_
    rw [mem_support_iff, coeff_one] at ha
    split_ifs at ha with h0
    · subst h0; simp [indexWeight]
    · exact absurd rfl ha
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedHomog_mul_mem (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem mem_weight_at_most_one_of_le {dep : ι → ℕ} {Q : CoordPolynomial K dep} {γ γ' : ℝ} (h :
    Q ∈ weightAtMost p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hγ

private def coordFiberEquivFin (n : ℕ) (l : ι) : {v : CoordIndex (fun _ : ι => n) // v.1.1 = l} ≃ Fin n where
  toFun v := ⟨v.1.1.2, v.1.2⟩
  invFun j := ⟨⟨(l, j), j.2⟩, rfl⟩
  left_inv v := by
    obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
    dsimp only at hl
    subst hl
    rfl
  right_inv _ := rfl

private theorem prod_split_coord_fiber [Fintype ι] [DecidableEq ι] {M : Type} [CommMonoid M] (n : ℕ) (l : ι)
    (f : CoordIndex (fun _ : ι => n) → M) :
    ∏ v, f v = (∏ j : Fin n, f ⟨(l, j), j.2⟩) * ∏ v : {v : CoordIndex (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : CoordIndex (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.prod_equiv (coordFiberEquivFin n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem sum_split_coord_fiber [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (f : CoordIndex (fun _ : ι => n) → ℝ) :
    ∑ v, f v = (∑ j : Fin n, f ⟨(l, j), j.2⟩) + ∑ v : {v : CoordIndex (fun _ : ι => n) // ¬ v.1.1 = l}, f v.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : CoordIndex (fun _ : ι => n) => v.1.1 = l) f]
  congr 1
  refine Fintype.sum_equiv (coordFiberEquivFin n l) _ _ fun v => ?_
  obtain ⟨⟨⟨l', j⟩, hj⟩, hl⟩ := v
  dsimp only at hl
  subst hl
  rfl

private theorem index_weight_eq_sum_univ [Fintype ι] {dep : ι → ℕ} (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul]

private theorem monomial_one_eq_prod_X_pow [Fintype ι] {dep : ι → ℕ} (a : WittMultiIndex dep) :
    (monomial a (1 : K) : CoordPolynomial K dep) = ∏ v, X v ^ a v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

private theorem monomial_split_witt_coeffs [Fintype ι] [DecidableEq ι] (n : ℕ) (l : ι) (a : WittMultiIndex fun _ : ι => n) :
    (monomial a (1 : K) : CoordPolynomial K fun _ : ι => n) =
      (∏ j : Fin n, (wittVariables p (fun _ : ι => n) K l).coeff j ^ a ⟨(l, (j : ℕ)), j.2⟩) *
        ∏ v : {v : CoordIndex (fun _ : ι => n) // ¬ v.1.1 = l}, X v.1 ^ a v.1 := by
  rw [monomial_one_eq_prod_X_pow, prod_split_coord_fiber n l]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [witt_variables_coeff_of_lt2 l j.2]
  exact rfl

private theorem coord_weight_uniform_depth {n : ℕ} (hn : 1 ≤ n) (l : ι) {j : ℕ} (h : j < n) :
    coordWeight p (dep := fun _ : ι => n) ⟨(l, j), h⟩ = (p : ℝ) ^ j / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

end params2

private theorem pow_succ_div_pow_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n = (p : ℝ) ^ i / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, add_comm 1 m, pow_succ, pow_succ]
  field_simp

private theorem weighted_monomial_factor_reduction (hW : wittProductCoeffDivisibility) {p : ℕ} [Fact p.Prime] {n k R : ℕ}
    (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R) (E : ℝ) (hn : 1 ≤ n) (hExpPow2 : ((e : ℕ) + 1 : ℝ) * E ≤ k)
    (a : WittMultiIndex fun _ : FactorSystemVar R => n) (hAMem2 : indexWeight p 1 a ≤ E) (haAux : (g :
        ℝ) + 1 ≤ indexWeight p (valueSlotWeight R) a) :
    (monomial a (1 : PrimeCoordinates.PrimeFieldClosure p) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        FactorSystemVar R => n) ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e,
              0)) : MvPolynomial (FactorSystemVar R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F)) *
            weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : (0 : ℝ) < (p : ℝ) ^ (n - 1) := pow_pos hp0 _
  set W := (wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inr (e, 0))) ^ (e : ℕ) *
    wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inr (e, 1)) with hCast2
  set ρ := wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 2) - W with hRhoDef
  have hrel : wittFactorRelations p n R F (Sum.inr e) = ρ := by
    rw [hRhoDef, hCast2]
    simp [wittFactorRelations, factorRelations]
  have hWRho : W + ρ = wittVariables p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) (Sum.inl 2) := by
    rw [hRhoDef]; ring
  set N : ℕ := ∑ j : Fin n, a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ * p ^ (j : ℕ) with hNSpec
  set minScale : ℝ := ∑ v : {v : CoordIndex (fun _ : FactorSystemVar R => n) // ¬ v.1.1 = Sum.inl 2}, (a v.1 : ℝ) * coordWeight p v.1
    with hIndexEq14
  have hNBound3 : ∑ j : Fin n, (a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ : ℝ) * coordWeight p (dep := fun _ : FactorSystemVar R => n)
      ⟨(Sum.inl 2, (j : ℕ)), j.2⟩ = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [hNSpec]; push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coord_weight_uniform_depth hn]; ring
  have hdeg : indexWeight p 1 a = (N : ℝ) / (p : ℝ) ^ (n - 1) + minScale := by
    rw [index_weight_eq_sum_univ, sum_split_coord_fiber n (Sum.inl 2), ← hNBound3, hIndexEq14]
    simp
  have hDegLe5 : indexWeight p (valueSlotWeight R) a = (N : ℝ) / (p : ℝ) ^ (n - 1) := by
    rw [index_weight_eq_sum_univ, sum_split_coord_fiber n (Sum.inl 2), ← hNBound3]
    have h2 : ∑ v : {v : CoordIndex (fun _ : FactorSystemVar R => n) // ¬ v.1.1 = Sum.inl 2},
        (a v.1 : ℝ) * (valueSlotWeight R v.1.1.1 * coordWeight p v.1) = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [valueSlotWeight, v.2]
    rw [h2, add_zero]
    simp [valueSlotWeight]
  have hdR : 0 ≤ minScale := Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos (p := p) v.1).le
  have hDE : (N : ℝ) / (p : ℝ) ^ (n - 1) + minScale ≤ E := hdeg ▸ hAMem2
  have hgEq2 : (g : ℝ) + 1 ≤ (N : ℝ) / (p : ℝ) ^ (n - 1) := hDegLe5 ▸ haAux
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have he0 : (0 : ℝ) ≤ (e : ℕ) := Nat.cast_nonneg _
  have hENonneg : 0 ≤ E := by linarith
  have hStepAux : ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1) + minScale) ≤ k :=
    (mul_le_mul_of_nonneg_left hDE (by linarith)).trans hExpPow2
  have hELe7 : E ≤ k := by nlinarith
  have hNLe3 : (g + 1) * p ^ (n - 1) ≤ N := by
    have h1 := (le_div_iff₀ hs0).1 hgEq2
    exact_mod_cast h1
  have hMulMem10 : ∀ b' : Fin n → ℕ, ∏ i : Fin n, W.coeff i ^ b' i ∈ weightAtMost p (fun _ : FactorSystemVar R => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b' i * p ^ (i : ℕ) : ℕ) :
          ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro b'
    refine mem_weight_at_most_one_of_le (prod_mem_weight_at_most_one Finset.univ _ (fun i : Fin n => (b' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_weight_le (witt_pow_mul_coeff_mem_weightAtMost n _ _ _ i) (b' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, pow_succ_div_pow_eq hn]
    ring
  have hProdWeight3 : ∀ c' : Fin n → ℕ, ∏ i : Fin n, ρ.coeff i ^ c' i ∈ weightAtMost p (fun _ : FactorSystemVar R => n)
      (PrimeCoordinates.PrimeFieldClosure p) 1 (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c' i * p ^ (i : ℕ) : ℕ) :
          ℝ) / (p : ℝ) ^ (n - 1))) := by
    intro c'
    refine mem_weight_at_most_one_of_le (prod_mem_weight_at_most_one Finset.univ _ (fun i : Fin n => (c' i : ℝ) *
      ((((e : ℕ) : ℝ) + 1) * (p : ℝ) ^ ((i : ℕ) + 1) / (p : ℝ) ^ n))
      fun i _ => pow_mem_weight_le (witt_sub_pow_mul_coeff_weightAtMost n _ _ _ _ i) (c' i)) (le_of_eq ?_)
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_div_assoc, pow_succ_div_pow_eq hn]
    ring
  set weightedSections := ∏ v : {v : CoordIndex (fun _ : FactorSystemVar R => n) // ¬ v.1.1 = Sum.inl 2},
    (X v.1 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) ^ a v.1 with hSumEq25
  have hRStep : weightedSections ∈ weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 minScale :=
    prod_mem_weight_at_most_one _ _ _ fun v _ => pow_mem_weight_le (mem_weightAtMost_iff.2 fun b hb =>
        (mem_exactWeight_iff.1 (X_mem_exact_weight_one v.1) b hb).le) (a v.1)
  have hmono : (monomial a (1 : PrimeCoordinates.PrimeFieldClosure p) : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) =
      (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) * weightedSections := by
    rw [hWRho, hSumEq25]
    exact monomial_split_witt_coeffs n (Sum.inl 2) a
  have hSpan := witt_add_monomial_mem_weight_span (K := PrimeCoordinates.PrimeFieldClosure p) n W ρ
    (fun j : Fin n => a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩)
  have hNz2 : 0 < n := by omega
  have hFrob : wittFrobeniusSubstitution p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p)
      (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (FactorSystemVar R) ℤ)) =
      X (⟨(Sum.inr (e, 0), 0), hNz2⟩ : CoordIndex fun _ : FactorSystemVar R => n) ^ p ^ (n - 1) := by
    simp only [wittFrobeniusSubstitution, map_X, aeval_X]
    rw [witt_variables_coeff_of_lt2 (Sum.inr (e, 0)) hNz2] <;> exact rfl
  rw [hFrob, hmono]
  revert hSpan
  generalize (∏ j : Fin n, (W + ρ).coeff j ^ a ⟨(Sum.inl 2, (j : ℕ)), j.2⟩) = z
  intro hz
  induction hz using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mem z hz =>
    obtain ⟨b, c, hbc, rfl⟩ := hz
    have hsum : (∑ i : Fin n, b i * p ^ (i : ℕ)) + ∑ i : Fin n, c i * p ^ (i : ℕ) = N := by
      rw [hNSpec, ← hbc, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * weightedSections =
        (∏ i : Fin n, ρ.coeff i ^ c i) * ((∏ i : Fin n, W.coeff i ^ b i) * weightedSections) := by
      rw [Finset.prod_mul_distrib]; ring
    have hDegAux2 : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * weightedSections ∈
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
      rw [hsplit]
      refine mem_weight_at_most_one_of_le (mul_mem_weightAtMost (hProdWeight3 c) (mul_mem_weightAtMost (hMulMem10 b) hRStep)) ?_
      refine le_trans ?_ hStepAux
      have hN' : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) + ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) = N := by
        exact_mod_cast hsum
      have key : ((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) +
          (((e : ℕ) + 1 : ℝ) * (((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1)) + minScale) =
          ((e : ℕ) + 1 : ℝ) * ((N : ℝ) / (p : ℝ) ^ (n - 1)) + minScale := by
        rw [← hN', add_div]; ring
      have h3 : minScale ≤ ((e : ℕ) + 1 : ℝ) * minScale := by nlinarith
      rw [key]; nlinarith
    by_cases hc : p ^ (n - 1) ≤ ∑ i : Fin n, c i * p ^ (i : ℕ)
    ·
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right ?_) ?_
      · set leftExponent := ∏ i : Fin n, (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ : CoordIndex fun _ : FactorRelationIdx R => n) :
          CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorRelationIdx R => n) ^ c i with hProdEq12
        have hRealization : ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorRelationIdx R =>
            n) (wittFactorRelations p n R F) leftExponent =
            ∏ i : Fin n, ρ.coeff i ^ c i := by
          rw [hProdEq12, map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_pow, ev_coord_eq_coeff, hrel]
        have hrm := prod_mem_exact_weight_one (p := p) Finset.univ (fun i : Fin n => (X (⟨(Sum.inr e, (i : ℕ)), i.2⟩ :
          CoordIndex fun _ : FactorRelationIdx R => n) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
              FactorRelationIdx R => n) ^ c i)
          (fun i => (c i : ℝ) * coordWeight p (dep := fun _ : FactorRelationIdx R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩)
          fun i _ => weightedHomog_pow_mem (X_mem_exact_weight_one _) (c i)
        have hγ : ∑ i : Fin n, (c i : ℝ) * coordWeight p (dep := fun _ : FactorRelationIdx R => n) ⟨(Sum.inr e, (i : ℕ)), i.2⟩ =
            ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coord_weight_uniform_depth hn]; ring
        have hc' : (p : ℝ) ^ (n - 1) ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast hc
        have hLeading : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_left _ _)
        have hControl4 : 1 ≤ ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) := (one_le_div hs0).2 hc'
        have hle : ((∑ i : Fin n, c i * p ^ (i : ℕ) : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ k := by
          have := div_le_div_of_nonneg_right hLeading hs0.le
          linarith
        rw [← hRealization]
        refine Submodule.mem_map_of_mem (f := (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorRelationIdx R => n)
          (wittFactorRelations p n R F)).toLinearMap) (Submodule.mem_inf.2 ⟨?_, ?_⟩)
        · exact mem_weightedDegGeOne.2 fun x hx => by rw [mem_exactWeight_iff.1 hrm x hx, hγ]; exact hControl4
        · exact mem_weightAtMost_iff.2 fun x hx => by rw [mem_exactWeight_iff.1 hrm x hx, hγ]; exact hle
      · refine mem_weight_at_most_one_of_le (mul_mem_weightAtMost (hMulMem10 b) hRStep) ?_
        refine le_trans ?_ hStepAux
        have hbAux : ((∑ i : Fin n, b i * p ^ (i : ℕ) : ℕ) : ℝ) ≤ N := by exact_mod_cast (hsum ▸ Nat.le_add_right _ _)
        have h4 := div_le_div_of_nonneg_right hbAux hs0.le
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (e : ℕ) + 1 by linarith)
        have h3 : minScale ≤ ((e : ℕ) + 1 : ℝ) * minScale := by nlinarith
        nlinarith
    ·
      push_neg at hc
      have hwb : g * p ^ (n - 1) ≤ ∑ i : Fin n, b i * p ^ (i : ℕ) := by nlinarith
      set v0 : CoordIndex (fun _ : FactorSystemVar R => n) := ⟨(Sum.inr (e, 0), 0), hNz2⟩ with hv0
      have hdvd : (X v0 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R =>
          n) ^ (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)) ∣
          ∏ i : Fin n, W.coeff i ^ b i := by
        by_cases hμ : (e : ℕ) ≤ n - 1
        · rw [Nat.sub_eq_zero_of_le hμ, zero_mul, mul_zero, pow_zero]
          exact one_dvd _
        · push_neg at hμ
          have hdi : ∀ i : Fin n, (X v0 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ)) ∣ W.coeff i := fun i => by
            have h1 := hW p (FactorSystemVar R) (fun _ => n) (Sum.inr (e, 0)) (Sum.inr (e, 1)) e i i.2 (by omega)
            rw [Ideal.mem_span_singleton] at h1
            exact dvd_trans (pow_dvd_pow _ (Nat.mul_le_mul_right _ (by omega))) h1
          have h2 := Finset.prod_dvd_prod_of_dvd (s := Finset.univ)
            (fun i : Fin n => (X v0 : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n) ^
              (((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i))
            (fun i : Fin n => W.coeff i ^ b i) fun i _ => by rw [pow_mul]; exact pow_dvd_pow_of_dvd (hdi i) _
          rw [Finset.prod_pow_eq_pow_sum] at h2
          refine dvd_trans (pow_dvd_pow _ ?_) h2
          rw [show ∑ i : Fin n, ((e : ℕ) - (n - 1)) * p ^ (i : ℕ) * b i =
              ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          calc p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g) = ((e : ℕ) - (n - 1)) * (g * p ^ (n - 1)) := by ring
            _ ≤ ((e : ℕ) - (n - 1)) * ∑ i : Fin n, b i * p ^ (i : ℕ) := Nat.mul_le_mul_left _ hwb
      obtain ⟨t, ht⟩ := hdvd
      have hfac : (∏ i : Fin n, W.coeff i ^ b i * ρ.coeff i ^ c i) * weightedSections =
          (X v0 ^ p ^ (n - 1)) ^ (((e : ℕ) - (n - 1)) * g) * (t * (∏ i : Fin n, ρ.coeff i ^ c i) * weightedSections) := by
        rw [hsplit, ht, ← pow_mul]; ring
      rw [hfac]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine weightAtMost_of_monomial_mul (a := Finsupp.single v0 (p ^ (n - 1) * (((e : ℕ) - (n - 1)) * g)))
        (fun _ => zero_le_one) ?_
      rw [← X_pow_eq_monomial, pow_mul, ← hfac]
      exact hDegAux2

theorem factor_system_weight_reduction (hW : wittProductCoeffDivisibility) : frobeniusGroupPowerReduction := by
  intro p _ n k R F g e E P hn hExpPow2 hP
  classical
  obtain ⟨hDetermined2, hgPower⟩ := Submodule.mem_inf.1 hP
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : PrimeCoordinates.PrimeFieldClosure p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _
    (weighted_monomial_factor_reduction hW F g e E hn hExpPow2 a (mem_weightAtMost_iff.1 hDetermined2 a ha)
        (mem_weightedDegGeOne.1 hgPower a ha))

end ArithmeticCore.Roth2
