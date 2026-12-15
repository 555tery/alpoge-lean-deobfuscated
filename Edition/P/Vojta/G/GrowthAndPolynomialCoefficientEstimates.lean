/- Reading edition
Proves arithmetic bounds for iterated growth functions, estimates absolute coefficient
sums of integer polynomials and bounds the number of monomials of fixed degree.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Vojta.S.SpecializationOfClearedAuxiliaryRelations

@[expose] public section

namespace ArithmeticCore.V.Vojta.TransferCertificate.MonomialConstruction
open MvPolynomial ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2

section CoordinateBounds2

variable {G : ℕ → ℕ}

theorem lt_apply3 (hG : Good G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_le_iterate_of_le24 (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (lt_apply3 hG b).le) h b

theorem le_growth_iterate (hG : Good G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (lt_apply3 hG _))

theorem le_iterate_of_le_of_le5 (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_le_iterate_of_le24 hG h b)

theorem arithmetic_le_growth_iterate (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem val_add_le (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (arithmetic_le_growth_iterate hG (le_iterate_of_le_of_le5 hG hx (le_max_left i j))
    (le_iterate_of_le_of_le5 hG hy (le_max_right i j))).1

theorem val_prod_le_add (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (arithmetic_le_growth_iterate hG (le_iterate_of_le_of_le5 hG hx (le_max_left i j))
    (le_iterate_of_le_of_le5 hG hy (le_max_right i j))).2.1

theorem twice_pow_le (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (arithmetic_le_growth_iterate hG (le_iterate_of_le_of_le5 hG hx (le_max_left i j))
    (le_iterate_of_le_of_le5 hG hy (le_max_right i j))).2.2

theorem factorial_le_growth (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (arithmetic_le_growth_iterate hG hx hx).2.2

theorem growth_le_step (hG : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_le_jump (hG : Good G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ jump2 G b :=
  iterate_le_iterate_of_le24 hG (hi.trans (le_growth_iterate hG 99 b)) b

end CoordinateBounds2

section Norms

variable {σ τ : Type*}

def coeffL1Norm9 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeffL1Norm_eq_sum_of_support_subset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffL1Norm9 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem coeffL1Norm_add_le3 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (P + Q) ≤ coeffL1Norm9 P + coeffL1Norm9 Q := by
  classical
  rw [coeffL1Norm_eq_sum_of_support_subset support_add,
    coeffL1Norm_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    coeffL1Norm_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem coeffL1Norm_neg2 (P : MvPolynomial σ ℤ) : coeffL1Norm9 (-P) = coeffL1Norm9 P := by
  simp [coeffL1Norm9, support_neg]

theorem coeff_abs_sum_sub_le2 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (P - Q) ≤ coeffL1Norm9 P + coeffL1Norm9 Q := by
  rw [sub_eq_add_neg, ← coeffL1Norm_neg2 Q]
  exact coeffL1Norm_add_le3 P (-Q)

theorem coeffL1Norm_sum_le3 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm9 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm9 (f i) :=
  Finset.le_sum_of_subadditive coeffL1Norm9 (by simp [coeffL1Norm9]) coeffL1Norm_add_le3 s f

theorem coeffL1Norm_monomial_le2 (a : σ →₀ ℕ) (c : ℤ) : coeffL1Norm9 (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeffL1Norm_eq_sum_of_support_subset support_monomial_subset]
  simp [coeff_monomial]

theorem coeff_abs_sum_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (monomial a c * Q) ≤ c.natAbs * coeffL1Norm9 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (coeffL1Norm_sum_le3 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact coeffL1Norm_monomial_le2 _ _

theorem coeffL1Norm_mul_le2 (P Q : MvPolynomial σ ℤ) :
    coeffL1Norm9 (P * Q) ≤ coeffL1Norm9 P * coeffL1Norm9 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (coeffL1Norm_sum_le3 _ _).trans ((Finset.sum_le_sum fun a _ =>
    coeff_abs_sum_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem coeffL1Norm_rename_le3 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffL1Norm9 (rename f P) ≤ coeffL1Norm9 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeffL1Norm_sum_le3 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact coeffL1Norm_monomial_le2 _ _

theorem coeffL1Norm_X_pow_le_one (i : σ) (m : ℕ) : coeffL1Norm9 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact coeffL1Norm_monomial_le2 _ _

theorem coeffL1Norm_X_le_one (i : σ) : coeffL1Norm9 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using coeffL1Norm_X_pow_le_one i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem bounded_parametricClearedSubstitution (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hAELeG : a + E ≤ g)
    (hκ : κ ≤ g) (hMonDeg3 : ∀ i, (mon i).degree = κ) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    Bounded2 (g + 1) (clearedMonomial den num e u a E mon q) := by
  have hPowBound8 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have hdStep : ∀ v, (X v : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have hXBound2 : ∀ v, coeffL1Norm9 (X v : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) ≤ 1 := coeffL1Norm_X_le_one
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, Bounded2 g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ AuxiliaryRelationVar α β μ) P).totalDegree ≤ g ∧
      coeffL1Norm9 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ AuxiliaryRelationVar α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (coeffL1Norm_rename_le3 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ AuxiliaryRelationVar α β μ, (X v : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ).totalDegree = 1 ∧
      coeffL1Norm9 (X v : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ) ≤ 1 := fun v => ⟨hdStep v, hXBound2 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [clearedMonomial]
    obtain ⟨d2, hDegBound33⟩ := hrd (num l) (hnum l)
    obtain ⟨hxBound3, hxPolar⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_abs_sum_sub_le2 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)
      omega
    · have h1 := (coeffL1Norm_mul_le2 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 hxPolar)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨hDerivFormula, hValAux10⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, hDegBound33⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [clearedMonomial]
      refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_abs_sum_sub_le2 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (coeffL1Norm_mul_le2
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [clearedMonomial]
      refine ⟨(totalDegree_sub _ _).trans ?_, (coeff_abs_sum_sub_le2 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ AuxiliaryRelationVar α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ AuxiliaryRelationVar α β μ) E
        omega
      · have h1 := (coeffL1Norm_mul_le2
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (coeffL1Norm_X_pow_le_one _ a) (coeffL1Norm_X_pow_le_one _ E))
        omega
  · simp only [clearedMonomial]
    set normExponent : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have complexDimension2 : normExponent.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (hMonDeg3 i).le
    have nm : coeffL1Norm9 normExponent ≤ 1 := (coeffL1Norm_rename_le3 _ _).trans (coeffL1Norm_monomial_le2 _ _)
    set x₁ : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ AuxiliaryRelationVar α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := hdStep _
    have e2 : x₂.totalDegree = 1 := hdStep _
    have e3 : x₃.totalDegree = 1 := hdStep _
    have hEstimate12 : x₄.totalDegree = 1 := hdStep _
    have f1 : coeffL1Norm9 x₁ ≤ 1 := hXBound2 _
    have f2 : coeffL1Norm9 x₂ ≤ 1 := hXBound2 _
    have hCombined3 : coeffL1Norm9 x₃ ≤ 1 := hXBound2 _
    have hConstraint : coeffL1Norm9 x₄ ≤ 1 := hXBound2 _
    refine ⟨(totalDegree_sub x₁ (x₂ * normExponent + x₃ * x₄)).trans ?_,
      (coeff_abs_sum_sub_le2 x₁ (x₂ * normExponent + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * normExponent) (x₃ * x₄)
      have := totalDegree_mul x₂ normExponent
      have := totalDegree_mul x₃ x₄
      omega
    · have := coeffL1Norm_add_le3 (x₂ * normExponent) (x₃ * x₄)
      have h1 := (coeffL1Norm_mul_le2 x₂ normExponent).trans (Nat.mul_le_mul f2 nm)
      have h2 := (coeffL1Norm_mul_le2 x₃ x₄).trans (Nat.mul_le_mul hCombined3 hConstraint)
      omega

end Relations

abbrev HomogeneousIndex (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_fixed_degree_le (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem geometric_sum_growth_bound (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have hWMulDLe : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have hGeomSumMul : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, hGeomSumMul]
        ring

end ArithmeticCore.V.Vojta.TransferCertificate.MonomialConstruction
