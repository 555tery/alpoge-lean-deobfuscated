/- Reading edition
Proves linearity of directional logarithmic derivatives and constructs polynomial
numerators with explicit degree and coefficient bounds using lifted coefficient
derivatives.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements
public import P.Arithmetic.P.PolynomialSizeArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SumLift
open Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.PolynomialSizeArithmetic
open ArithmeticCore.Heights6.ExplicitInequalities2.Sized2 (coeffAbsSum coeffAbsSum_add_subadditive)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def coeffDirectionalDeriv (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * evalCoeffPoly c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem residue_ratio_eq_sub_div (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.residueRatio c t ϑ z f = coeffDirectionalDeriv c t ϑ z f -
      evalCoeffPoly c t ϑ (derivative f) * coeffDirectionalDeriv c t ϑ z 𝒮.W / evalCoeffPoly c t ϑ (derivative 𝒮.W) := rfl

theorem coeff_directional_deriv_add (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    coeffDirectionalDeriv c t ϑ (z + z') h = coeffDirectionalDeriv c t ϑ z h + coeffDirectionalDeriv c t ϑ z' h := by
  simp only [coeffDirectionalDeriv, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem coeff_directional_deriv_smul (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    coeffDirectionalDeriv c t ϑ (a • z) h = a * coeffDirectionalDeriv c t ϑ z h := by
  simp only [coeffDirectionalDeriv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem coeff_directional_deriv_zero (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : coeffDirectionalDeriv c t ϑ 0 h = 0 := by
  simp [coeffDirectionalDeriv]

theorem log_deriv_add (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (z + z') l = 𝒮.logDeriv4 c t ϑ z l + 𝒮.logDeriv4 c t ϑ z' l := by
  simp only [ScaledEmbedding.logDeriv4, residue_ratio_eq_sub_div, coeff_directional_deriv_add]
  ring

theorem log_deriv_direction_smul2 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (a • z) l = a * 𝒮.logDeriv4 c t ϑ z l := by
  simp only [ScaledEmbedding.logDeriv4, residue_ratio_eq_sub_div, coeff_directional_deriv_smul]
  ring

theorem log_deriv_zero (l : σ ⊕ Fin r) : 𝒮.logDeriv4 c t ϑ 0 l = 0 := by
  simp [ScaledEmbedding.logDeriv4, residue_ratio_eq_sub_div, coeff_directional_deriv_zero]

theorem log_deriv_direction_sum_smul3 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.logDeriv4 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using log_deriv_zero 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, log_deriv_add, log_deriv_direction_smul2, ih]

theorem log_deriv_direction_sum_elim_eq_add_sum (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim z y) l = 𝒮.logDeriv4 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, log_deriv_add, log_deriv_direction_sum_smul3]

theorem log_deriv_left_linear_comb {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.logDeriv4 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, log_deriv_direction_sum_smul3]

end Linear

section ForGenericSequence
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def liftedCoeffDirectionalDeriv (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def liftedImplicitDerivNumerator (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  liftedCoeffDirectionalDeriv emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * liftedCoeffDirectionalDeriv emb Z 𝒮.W

def liftedLogDerivNumerator (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  liftedImplicitDerivNumerator 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - liftedImplicitDerivNumerator 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem eval_coeff_poly_lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly p t θ (lift emb h) = evalCoeffPoly (p ∘ emb) t θ h := by
  unfold evalCoeffPoly lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evaluationHom2]
  · cases i <;> simp [evaluationHom2]

theorem eval_lifted_coeff_directional_deriv (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly p t θ (liftedCoeffDirectionalDeriv emb Z h) = coeffDirectionalDeriv (p ∘ emb) t θ (fun k => evaluationHom2 p t (Z k)) h := by
  unfold liftedCoeffDirectionalDeriv coeffDirectionalDeriv
  rw [show evalCoeffPoly p t θ = fun a => a.eval₂ (evaluationHom2 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← eval_coeff_poly_lift emb p t θ]
  rfl

theorem eval_residue_numerator (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : evalCoeffPoly (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    evalCoeffPoly p t θ (liftedImplicitDerivNumerator 𝒮 emb Z h) =
      𝒮.residueRatio (p ∘ emb) t θ (fun k => evaluationHom2 p t (Z k)) h * evalCoeffPoly (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalCoeffPoly p t θ (a * b) = evalCoeffPoly p t θ a * evalCoeffPoly p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalCoeffPoly p t θ (a - b) = evalCoeffPoly p t θ a - evalCoeffPoly p t θ b :=
    fun a b => eval₂_sub _
  rw [liftedImplicitDerivNumerator, e', e, e, eval_lifted_coeff_directional_deriv, eval_lifted_coeff_directional_deriv, eval_coeff_poly_lift, eval_coeff_poly_lift, residue_ratio_eq_sub_div]
  field_simp

theorem eval_log_deriv_numerator (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : evalCoeffPoly (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : evalCoeffPoly (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : evalCoeffPoly (p ∘ emb) t θ 𝒮.B ≠ 0) :
    evalCoeffPoly p t θ (liftedLogDerivNumerator 𝒮 emb Z l) = 𝒮.logDeriv4 (p ∘ emb) t θ (fun k => evaluationHom2 p t (Z k)) l *
      (evalCoeffPoly (p ∘ emb) t θ (derivative 𝒮.W) * evalCoeffPoly (p ∘ emb) t θ (𝒮.A l) * evalCoeffPoly (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalCoeffPoly p t θ (a * b) = evalCoeffPoly p t θ a * evalCoeffPoly p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), evalCoeffPoly p t θ (a - b) = evalCoeffPoly p t θ a - evalCoeffPoly p t θ b :=
    fun a b => eval₂_sub _
  rw [liftedLogDerivNumerator, e', e, e, eval_residue_numerator 𝒮 emb p t θ Z _ hW, eval_residue_numerator 𝒮 emb p t θ Z _ hW,
    eval_coeff_poly_lift, eval_coeff_poly_lift, ScaledEmbedding.logDeriv4]
  field_simp

end ForGenericSequence

section TranscendenceBasisAlgSize

theorem bounded_rename_of_injective23 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : Bounded2 b P) : Bounded2 b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem coeff_abs_sum_sum_le6 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    coeffAbsSum (∑ i ∈ u, f i) ≤ ∑ i ∈ u, coeffAbsSum (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (coeffAbsSum_add_subadditive _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_abs_sum_monomial_le4 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    coeffAbsSum (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold coeffAbsSum
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem finsupp_apply_le_sum2 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem bounded_pderiv {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : Bounded2 b P) (k : α) :
    Bounded2 (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show coeffAbsSum _ ≤ _
    have hP2 : coeffAbsSum P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc coeffAbsSum (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (coeff_abs_sum_sum_le6 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (coeff_abs_sum_monomial_le4 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (finsupp_apply_le_sum2 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = coeffAbsSum P * b := by rw [coeffAbsSum, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem coeff_of_coeffwise_pderiv {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem sized_coeffwise_pderiv {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : Sized2 d b h) (k : α) :
    Sized2 d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [coeff_of_coeffwise_pderiv]; exact bounded_pderiv (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [coeff_of_coeffwise_pderiv, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem sized_lift (hInj30 : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : Sized2 d b h) : Sized2 d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact bounded_rename_of_injective23 (hInj30.sumMap Function.injective_id) (hh.2 j)⟩

theorem sized_lifted_coeff_directional_deriv (hInj30 : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hDataZ : ∀ k, Bounded2 g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized2 d g h) :
    Sized2 d (3 * g + 1 + (Fintype.card γ + s)) (liftedCoeffDirectionalDeriv emb Z h) := by
  have hAllIndexProp : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), Sized2 d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact sized_mono (sized_mul (sized_C (hDataZ k)) (sized_lift hInj30 (sized_coeffwise_pderiv hh k))) (by omega) (by omega)
  have := sized_sum _ _ hAllIndexProp
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem sized_log_deriv_numerator (hInj30 : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (hDataZ : ∀ k, Bounded2 g (Z k)) (hW : Sized2 g g 𝒮.W) (hB : Sized2 g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : Sized2 g g (𝒮.A l)) : Sized2 (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (liftedLogDerivNumerator 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Sized2 g g h →
      Sized2 (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (liftedImplicitDerivNumerator 𝒮 emb Z h) := by
    intro h hh
    have h1 := sized_mul (sized_lifted_coeff_directional_deriv hInj30 hDataZ hh) (sized_lift hInj30 (sized_derivative hW))
    have h2 := sized_mul (sized_lift hInj30 (sized_derivative hh)) (sized_lifted_coeff_directional_deriv hInj30 hDataZ hW)
    have hDistConeLe : Sized2 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
    have h2' : Sized2 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
    exact sized_mono (sized_sub hDistConeLe h2') le_rfl (by omega)
  have h1 := sized_mul (hS _ hA) (sized_lift hInj30 hB)
  have h2 := sized_mul (hS _ hB) (sized_lift hInj30 hA)
  have hDistConeLe : Sized2 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
  have h2' : Sized2 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
  exact sized_mono (sized_sub hDistConeLe h2') le_rfl (by omega)

end TranscendenceBasisAlgSize

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.SumLift
