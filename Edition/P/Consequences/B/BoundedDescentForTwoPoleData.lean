/- Reading edition
Encodes two-pole relations by integer polynomial equations and uses a bounded common zero
hypothesis to recover coefficients of controlled height over a bounded number field.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.AdditionalResults.P.PublicModuleForwarder

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
namespace TwoPoleDescent
open Polynomial ArithmeticCore.V.Vojta NumberField Height Real

abbrev ParamVars3 (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def bivariatePoly (u : ParamVars3 d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def coeffPoly3 (u : ParamVars3 d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem sum_fin_ite_val_eq {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem coeff_poly_of_bounded_coeffs (u : ParamVars3 d n → k) (c : Fin 3) (j : ℕ) :
    (coeffPoly3 u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [coeffPoly3, finsetSum_coeff, coeff_monomial]
  exact sum_fin_ite_val_eq (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem coeff_coeff_bivariate_poly (u : ParamVars3 d n → k) (i j : ℕ) : ((bivariatePoly u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (bivariatePoly u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [bivariatePoly, finsetSum_coeff, coeff_monomial]
    exact sum_fin_ite_val_eq (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact sum_fin_ite_val_eq (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem natDegree_coeffPoly_le (u : ParamVars3 d n → k) (c : Fin 3) : (coeffPoly3 u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [coeff_poly_of_bounded_coeffs, dite_eq_right (by omega)]

theorem nat_degree_bivariate_poly_lt (u : ParamVars3 d n → k) (hd : 0 < d) : (bivariatePoly u).natDegree < d := by
  have : (bivariatePoly u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [coeff_coeff_bivariate_poly, dite_eq_right (by omega)]
    simp
  omega

theorem nat_degree_bivariate_coeff_le2 (u : ParamVars3 d n → k) (i : ℕ) : ((bivariatePoly u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_coeff_bivariate_poly]
    split_ifs <;> first | omega | rfl

theorem eval_poly_of_bounded_coeffs (u : ParamVars3 d n → k) (c : Fin 3) (v : k) :
    (coeffPoly3 u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [coeffPoly3, eval_finsetSum]

theorem eval_eval_bivariate_poly (u : ParamVars3 d n → k) (x y : k) : (bivariatePoly u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [bivariatePoly, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev parameterVar (x : ParamVars3 d n) : MvPolynomial (ParamVars3 d n) ℤ := MvPolynomial.X x

def numeratorEvalPoly (z : Fin 2 → ℤ) : MvPolynomial (ParamVars3 d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * parameterVar (.inl (i, j))

def homogeneousEvalPoly (c : Fin 3) (a b : MvPolynomial (ParamVars3 d n) ℤ) (e : ℕ) : MvPolynomial (ParamVars3 d n) ℤ :=
  ∑ j : Fin (n + 1), parameterVar (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def denominatorEvalPoly (t : ℤ) : MvPolynomial (ParamVars3 d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * parameterVar (.inr (.inl (0, j)))

def pointRelation2 (z : Fin 2 → ℤ) : MvPolynomial (ParamVars3 d n) ℤ :=
  MvPolynomial.C (z 0) * (numeratorEvalPoly z - parameterVar (.inr (.inr 0)) * denominatorEvalPoly (z 0)) *
    (numeratorEvalPoly z - parameterVar (.inr (.inr 1)) * denominatorEvalPoly (z 0)) *
      homogeneousEvalPoly 2 (numeratorEvalPoly z) (denominatorEvalPoly (z 0)) n - homogeneousEvalPoly 1
          (numeratorEvalPoly z) (denominatorEvalPoly (z 0)) (n + 2)

def nonvanishingRelation (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (ParamVars3 d n) ℤ :=
  parameterVar (.inl (i₀, j₀)) * parameterVar (.inr (.inl (0, e))) -
    parameterVar (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then parameterVar (.inr (.inl (0, j₀))) else 0)

def nonvanishingConstraint (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (ParamVars3 d n) ℤ :=
  parameterVar (.inr (.inr 2)) * (parameterVar (.inr (.inr 0)) - parameterVar (.inr (.inr 1))) *
    homogeneousEvalPoly 1 (parameterVar (.inr (.inr 0))) 1 n * homogeneousEvalPoly 1 (parameterVar (.inr (.inr 1))) 1 n *
      parameterVar (.inr (.inl (0, e))) * nonvanishingRelation i₀ i₁ j₀ e - 1

def relationSystem2 (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (ParamVars3 d n) ℤ) :=
  insert (nonvanishingConstraint i₀ i₁ j₀ e) (pointRelation2 '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : ParamVars3 d n → k)

theorem aeval_homogeneous_eval_poly (c : Fin 3) (a b : MvPolynomial (ParamVars3 d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (homogeneousEvalPoly c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [homogeneousEvalPoly]

theorem homogeneous_sum_eq_mul_eval_div (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (coeffPoly3 u c).eval (a / b) := by
  rw [eval_poly_of_bounded_coeffs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem aeval_denominator_eval_poly (t : ℤ) : MvPolynomial.aeval u (denominatorEvalPoly t) = (coeffPoly3 u 0).eval (t : k) := by
  rw [eval_poly_of_bounded_coeffs]
  simp [denominatorEvalPoly, mul_comm]

theorem aeval_numerator_eval_poly (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (numeratorEvalPoly z) = (bivariatePoly u).evalEval (z 0 : k) (z 1 : k) := by
  rw [eval_eval_bivariate_poly]
  simp [numeratorEvalPoly, mul_comm]

theorem aeval_pointRelation_eq (z : Fin 2 → ℤ) (hb : (coeffPoly3 u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (pointRelation2 z) = (coeffPoly3 u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (evalFraction (bivariatePoly u) (coeffPoly3 u 0) z - u (.inr (.inr 0))) *
        (evalFraction (bivariatePoly u) (coeffPoly3 u 0) z - u (.inr (.inr 1))) *
          (coeffPoly3 u 2).eval (evalFraction (bivariatePoly u) (coeffPoly3 u 0) z) -
        (coeffPoly3 u 1).eval (evalFraction (bivariatePoly u) (coeffPoly3 u 0) z)) := by
  simp only [pointRelation2, map_sub, map_mul, aeval_homogeneous_eval_poly, aeval_denominator_eval_poly, aeval_numerator_eval_poly,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [homogeneous_sum_eq_mul_eval_div u 2 hb le_rfl, homogeneous_sum_eq_mul_eval_div u 1 hb (by omega)]
  have hWitness : (bivariatePoly u).evalEval (z 0 : k) (z 1 : k) =
      evalFraction (bivariatePoly u) (coeffPoly3 u 0) z * (coeffPoly3 u 0).eval (z 0 : k) := by
    rw [evalFraction, div_mul_cancel₀ _ hb]
  rw [show (bivariatePoly u).evalEval (z 0 : k) (z 1 : k) / (coeffPoly3 u 0).eval (z 0 : k) =
    evalFraction (bivariatePoly u) (coeffPoly3 u 0) z from rfl, hWitness]
  ring

theorem aeval_coefficient_minor (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (nonvanishingRelation i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [nonvanishingRelation, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem aeval_nonvanishing_constraint (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (nonvanishingConstraint i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (coeffPoly3 u 1).eval (u (.inr (.inr 0))) * (coeffPoly3 u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (nonvanishingRelation i₀ i₁ j₀ e) - 1 := by
  simp only [nonvanishingConstraint, map_sub, map_mul, map_one, aeval_homogeneous_eval_poly, MvPolynomial.aeval_X]
  rw [homogeneous_sum_eq_mul_eval_div u 1 one_ne_zero le_rfl, homogeneous_sum_eq_mul_eval_div u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem two_pole_data_of_common_zero {F : Type} [Field F] [CharZero F] (S : F → Prop) (hSZero : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : ParamVars3 d n → F) (hS : ∀ x, S (u x)) (hu : IsCommonZero (relationSystem2 T E i₀ i₁ j₀ e) u) :
    TwoPoleData S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [aeval_nonvanishing_constraint, sub_eq_zero] at hinv
  have hNonzero := one_ne_zero (α := F)
  rw [← hinv] at hNonzero
  simp only [mul_ne_zero_iff] at hNonzero
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, hpDvd3⟩, hbe⟩, hm⟩ := hNonzero
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((coeffPoly3 u c).coeff j) := fun c j => by
    rw [coeff_poly_of_bounded_coeffs]
    split_ifs
    exacts [hS _, hSZero]
  have hB : coeffPoly3 u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [coeff_poly_of_bounded_coeffs, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨bivariatePoly u, coeffPoly3 u 0, coeffPoly3 u 1, coeffPoly3 u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (coeffPoly3 u 0).eval (t : F) = 0),
    ⟨nat_degree_bivariate_poly_lt u (Nat.zero_lt_of_lt i₀.isLt), fun i => (nat_degree_bivariate_coeff_le2 u i).trans
      (by omega), hB, (natDegree_coeffPoly_le u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, hpDvd3, (natDegree_coeffPoly_le u 1).trans (by omega), (natDegree_coeffPoly_le u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [coeff_coeff_bivariate_poly]
    split_ifs
    exacts [hS _, hSZero, hSZero]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [coeff_coeff_bivariate_poly, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [coeff_poly_of_bounded_coeffs, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [aeval_coefficient_minor, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (coeffPoly3 u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (coeffPoly3 u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (natDegree_coeffPoly_le u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz hNormLe6
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at hNormLe6
    have hb : (coeffPoly3 u 0).eval (z 0 : F) ≠ 0 := hNormLe6.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, hNormLe6.1⟩, rfl⟩)
    rw [aeval_pointRelation_eq u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem exists_common_zero_of_two_pole_witness {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (hCoeffAux4 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (hpDvd3 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (evalFraction A B z - α) * (evalFraction A B z - β) * r.eval (evalFraction A B z) = p.eval (evalFraction A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : ParamVars3 d n → k, IsCommonZero (relationSystem2 T E i₀ i₁ j₀ e) u := by
  have hNonzero : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) hpDvd3) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ hNonzero).symm⟩
  set u : ParamVars3 d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have hPolyBound4 : ∀ c : Fin 3, coeffPoly3 u c = ![B, p, r] c := by
    intro c
    ext j
    rw [coeff_poly_of_bounded_coeffs]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : bivariatePoly u = A := by
    ext i j
    rw [coeff_coeff_bivariate_poly]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((hCoeffAux4 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : coeffPoly3 u 0 = B := hPolyBound4 0
  have h1 : coeffPoly3 u 1 = p := hPolyBound4 1
  have h2 : coeffPoly3 u 2 = r := hPolyBound4 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, hNormLe6⟩, rfl⟩
  · rw [aeval_nonvanishing_constraint, aeval_coefficient_minor, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz hNormLe6
    rw [← h0] at hb
    rw [aeval_pointRelation_eq u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section VariableIndex
variable {σ : Type}

def AdmissibleScale (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ Bounded2 s P

theorem AdmissibleScale.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : AdmissibleScale e s P) (he : e ≤ e') (hs : s ≤ s') :
    AdmissibleScale e' s' P :=
  ⟨h.1.trans he, (polynomial_bound_properties2 σ σ s s' P 0).1 hs h.2⟩

theorem admissible_scale_var (x : σ) : AdmissibleScale 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 x⟩

theorem admissible_scale_zero (e s : ℕ) : AdmissibleScale e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (polynomial_bound_properties2 σ σ s 0 0 0).2.1⟩

theorem admissible_scale_const {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : AdmissibleScale 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (polynomial_bound_properties2 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem admissible_scale_one (e s : ℕ) : AdmissibleScale e s (1 : MvPolynomial σ ℤ) := by
  simpa using (admissible_scale_const (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem AdmissibleScale.sub2 {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AdmissibleScale e s P) (hQ :
    AdmissibleScale e s Q) : AdmissibleScale e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (polynomial_bound_properties2 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((polynomial_bound_properties2 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem AdmissibleScale.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : AdmissibleScale e s P) (hQ : AdmissibleScale e' s' Q) :
    AdmissibleScale (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (polynomial_bound_properties2 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem AdmissibleScale.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : AdmissibleScale e s P) (m : ℕ) :
    AdmissibleScale (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (polynomial_bound_properties2 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem admissible_scale_sum {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, AdmissibleScale e s (f i)) :
    AdmissibleScale e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := polynomial_bound_properties2 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem AdmissibleScale.sized_of_admissibleScale {e s : ℕ} {P : MvPolynomial σ ℤ} (h : AdmissibleScale e s P) : Sized2 e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have hExp : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans hExp)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end VariableIndex

section RootDifferenceSystemSizeBound
variable {L : ℕ}

theorem admissible_numerator_eval_poly (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    AdmissibleScale 1 ((2 * n + 1) * L + 2 * n + 2) (numeratorEvalPoly (d := d) (n := n) z) := by
  have hValLe7 : ∀ (i : Fin d) (j : Fin (n + 1)), AdmissibleScale 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * parameterVar (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((admissible_scale_const ?_).mul (admissible_scale_var _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := admissible_scale_sum Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    admissible_scale_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => hValLe7 i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem admissible_denominator_eval_poly {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    AdmissibleScale 1 ((2 * n + 1) * L + 2 * n + 2) (denominatorEvalPoly (d := d) (n := n) t) := by
  have hValLe7 : ∀ j : Fin (n + 1), AdmissibleScale 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * parameterVar (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((admissible_scale_const ?_).mul (admissible_scale_var _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := admissible_scale_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => hValLe7 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem admissible_homogeneous_eval_poly {s e : ℕ} {a b : MvPolynomial (ParamVars3 d n) ℤ} (ha :
    AdmissibleScale 1 s a) (hb : AdmissibleScale 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : AdmissibleScale (e + 1) ((e + 1) * s + (n + 1)) (homogeneousEvalPoly c a b e) := by
  have hValLe7 : ∀ j : Fin (n + 1), AdmissibleScale (e + 1) ((e + 1) * s)
      (parameterVar (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((admissible_scale_var _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := admissible_scale_sum Finset.univ _ fun j (_ : j ∈ Finset.univ) => hValLe7 j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem admissible_two_pole_equations {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ relationSystem2 T E i₀ i₁ j₀ e,
      AdmissibleScale ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : ParamVars3 d n, AdmissibleScale 1 S (parameterVar x) := fun x => (admissible_scale_var x).mono le_rfl (by omega)
  have h1 : AdmissibleScale 1 S (1 : MvPolynomial (ParamVars3 d n) ℤ) := admissible_scale_one 1 S
  rintro f (rfl | ⟨z, ⟨hzBound3, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).sub2 (hX (.inr (.inr 1)))
    have hpα := admissible_homogeneous_eval_poly (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have hpDvd3 := admissible_homogeneous_eval_poly (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have hIte : AdmissibleScale 1 S (if (i₀ : ℕ) = 0 then parameterVar (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, admissible_scale_zero 1 S]
    have hMin2 := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).sub2 ((hX (.inl (i₁, e))).mul hIte)
    have hProdBound := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul hpDvd3).mul (hX (.inr (.inl (0, e))))).mul hMin2
    exact (hProdBound.mono (by nlinarith) (by nlinarith)).sub2 (admissible_scale_one _ _)
  · have hA := admissible_numerator_eval_poly (d := d) hdn (hz z hzBound3)
    have hB := admissible_denominator_eval_poly (d := d) (n := n) (hz z hzBound3 0)
    have hC : AdmissibleScale 1 S (MvPolynomial.C (z 0) : MvPolynomial (ParamVars3 d n) ℤ) :=
      (admissible_scale_const ((hz z hzBound3 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, AdmissibleScale 2 (S + S + 1) (numeratorEvalPoly (d := d) (n := n) z - parameterVar x * denominatorEvalPoly (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).sub2 ((hX x).mul hB)
    have h2 := admissible_homogeneous_eval_poly hA hB (by omega) le_rfl 2
    have h3 := admissible_homogeneous_eval_poly hA hB (by omega) (by omega : n ≤ n + 2) 1
    have hProdBound := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (hProdBound.mono (by nlinarith) (by nlinarith)).sub2 (h3.mono (by nlinarith) (by nlinarith))

end RootDifferenceSystemSizeBound

section Bounds

theorem natAbs_le_two_pow_ceil {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def scaleParameter2 (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem two_pole_cost_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * scaleParameter2 n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.add_le_iterate 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.val_prod_le_add g1 g1
  have hComp10 : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.growth_le_step g2
  have hComp11 : n + 12 ≤ G^[12] n := hG.1.add_le_iterate 12 n
  have hSizeBound9 : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.val_prod_le_add hComp11 hComp11
  have hGLe4 : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.val_prod_le_add hSizeBound9 (hG.1.up hComp11 (by norm_num))
  have hDoubleG : 2 * scaleParameter2 n ≤ G^[14] n := le_trans (by unfold scaleParameter2; nlinarith) hGLe4
  have hDoubleBound : G ((n + 3) ^ 2) * (2 * scaleParameter2 n) ≤ G^[15] n :=
      hG.1.val_prod_le_add (hG.1.up hComp10 (by norm_num)) hDoubleG
  exact hG.le hDoubleBound (by norm_num)

theorem le_twoPoleHeightFactor_mul (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ scaleParameter2 n * K := by
  unfold scaleParameter2
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end TwoPoleDescent

open Polynomial ArithmeticCore.V.Vojta NumberField Height Real TwoPoleDescent in
theorem bounded_descent_two_pole_data : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : BoundedNumberFieldZero G),
    NumberFieldDescendable G' TwoPoleData := by
  intro G G' hG zero d n J T hdn hIndexJ hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨hAConditions, hCoeffAux4, hB0, hB5, -, -⟩, hCeilBound3, hαβ, hpα, hpDvd3, hp, hr, -, -, -, hE, hTE⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact hCeilBound3 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((hCoeffAux4 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (hB5.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with hiBound3
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := exists_common_zero_of_two_pole_witness (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) hAConditions hCoeffAux4 hB5 hp hr hαβ hpα hpDvd3 hTE hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => natAbs_le_two_pow_ceil (hT z hz i)
  have hcard : Fintype.card (ParamVars3 d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, hUpper, hWitness, hHeight⟩ := zero ((n + 3) ^ 2) _ (ParamVars3 d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (admissible_two_pole_equations hdn hz f hf).sized_of_admissibleScale) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have hIdealLe : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := two_pole_cost_le_lift hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        scaleParameter2 n * (2 * J) := by
      have := le_twoPoleHeightFactor_mul n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((scaleParameter2 n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (scaleParameter2 n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * scaleParameter2 n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (scaleParameter2 n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * scaleParameter2 n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have hGStep : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold scaleParameter2; omega)) hN
  refine ⟨F, _, _, ⟨hUpper.1.trans hGStep, hUpper.2.trans key⟩,
    two_pole_data_of_common_zero _ ?_ (by omega) rfl v (fun x => (hHeight x).trans key) hWitness⟩
  simp only [logHeight₁_zero]
  positivity

end ArithmeticResults.IntegralPointCounting
