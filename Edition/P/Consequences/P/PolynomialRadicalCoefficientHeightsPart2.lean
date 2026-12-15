/- Reading edition
Combines divisibility properties of polynomial radicals with height bounds for normalized
solutions of linear systems to bound each coefficient of the radical.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.P.PolynomialLinearSystemHeightBound
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.AdditionalResults.P.PublicModuleForwarder
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.RadicalCoefficientBounds
open NumberField Module Polynomial ArithmeticCore.V.Vojta StatementData UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem monic_radical (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem dvd_radical_pow_natDegree :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have hdNonneg : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have hIndexWeightEq : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero hdNonneg, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (monic_radical a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ hdNonneg rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem radical_dvd_of_mul_derivative_eq [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have hIndexWeightEq : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have hdNonneg : derivative p ≠ 0 := fun h0 =>
          hIndexWeightEq.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h hdNonneg) (not_le.mpr (natDegree_derivative_lt hIndexWeightEq.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have hDistLe : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx hDistLe

end Radical

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

theorem ht_coord_le_tuple_height {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ Heights7.normalizedLogHeight2 x := by
  unfold Heights7.normalizedLogHeight2 ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem ht_mv_aeval_le_of_bounded {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : Bounded2 b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (PolynomialLinearSystemHeight.linearSystemHeightFactor 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, ht_zero]; exact hpos
  have key := PolynomialLinearSystemHeight.polynomial_linear_system_height_bound F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (ht_inv _).symm
    _ ≤ Heights7.normalizedLogHeight2 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        ht_coord_le_tuple_height (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end EffectiveMixedShimuraModelForm


section BoundedLinearSystemSolution
variable {F : Type} [Field F] [NumberField F]

theorem bounded_zero_and_one {κ : Type} (b : ℕ) :
    Bounded2 b (0 : MvPolynomial κ ℤ) ∧ Bounded2 b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := polynomial_bound_properties2 κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem ht_normalized_kernel_coord_le {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, Bounded2 b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (hWitness : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with hNSpec
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, Bounded2 b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(bounded_zero_and_one b).2, (bounded_zero_and_one b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have hRow : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have hMSome : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (hMSome x l).symm.trans (hx' (some l)))
      ((hRow x).symm.trans (hx' none))
  have hSpan : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, hSqrtM, hsspan, hBasisIndep⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk hBasisIndep (by rw [Subtype.range_coe, hsspan, hSpan])
  have : Fintype s := ((Set.finite_range M).subset hSqrtM).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let hIdentity5 : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let selectionMatrix : Fin N → Option ρ := fun j => (hSqrtM (hIdentity5 j).2).choose
  have hRep : ∀ j, M (selectionMatrix j) = hIdentity5 j := fun j => (hSqrtM (hIdentity5 j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (selectionMatrix j)) := by
    have := hBasisIndep.comp hIdentity5 hIdentity5.injective
    convert this using 1
    ext j : 1
    simp [hRep]
  have hSelInj : Function.Injective selectionMatrix := fun j j' h =>
    hIdentity5.injective (Subtype.ext (by rw [← hRep, ← hRep, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (selectionMatrix j) (e.symm i)
  have hLinIndep12 : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hLinIndep12)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, selectionMatrix p = none := by
    by_contra hNonzero
    push Not at hNonzero
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (hNonzero j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact hWitness l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (selectionMatrix (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have hDetAux4 : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (hSelInj (h.trans hp.symm))
      rw [hl']
      exact hWitness l'
  have key := PolynomialLinearSystemHeight.polynomial_linear_system_height_bound F N b κ Pm (fun _ _ => hA' _ _) z t hDetAux4 heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ Heights7.normalizedLogHeight2 t := ht_coord_le_tuple_height  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end BoundedLinearSystemSolution

section VariableIndex
variable {σ : Type}

theorem polynomial_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_X (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_c_of_nat_abs_le {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m h

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 hP

theorem bounded_mul44 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_sum14 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_det {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_option_equiv_left_coeff {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : Bounded2 g R)
    (k : ℕ) :
    Bounded2 g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end VariableIndex

section Bounds17
variable {F : Type} [Field F]

def polynomialOfCoeffs3 {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem coeff_polynomial_of_coeffs3 {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (polynomialOfCoeffs3 c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [polynomialOfCoeffs3, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem natDegree_poly_of_coeffs_le {m : ℕ} (c : Fin m → F) : (polynomialOfCoeffs3 c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem poly_of_coeffs_eq_self (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    polynomialOfCoeffs3 (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [coeff_polynomial_of_coeffs3]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeff_mul_derivative_sub_mul {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (polynomialOfCoeffs3 x * derivative Δ - polynomialOfCoeffs3 y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [polynomialOfCoeffs3, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem linear_system_height_factor_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    PolynomialLinearSystemHeight.linearSystemHeightFactor n b ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor n' b' := by
  unfold PolynomialLinearSystemHeight.linearSystemHeightFactor
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem ht_radical_coeff_le (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set D_one_pos := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have hFactorD : k ≤ D_one_pos := natDegree_radical_le
  have hB0 : 0 ≤ B := (ht_nonneg _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have hWDegree : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have hdNonneg : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : D_one_pos ≠ 0 := fun h => hdNonneg (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + D_one_pos := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero hdNonneg, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ D_one_pos - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (D_one_pos + 1) → F := fun c => Δ.coeff c
  let cP2 : ℕ → MvPolynomial (Fin (D_one_pos + 1)) ℤ := fun j =>
    if h : j ≤ D_one_pos then MvPolynomial.X ⟨j, by omega⟩ else 0
  have hGenCond : ∀ j, MvPolynomial.aeval z (cP2 j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ D_one_pos
    · simp [cP2, h, z]
    · simp only [cP2, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hcPBounded : ∀ j, Bounded2 1 (cP2 j) := by
    intro j
    by_cases h : j ≤ D_one_pos
    · simp only [cP2, h, dite_true]; exact bounded_X _
    · simp only [cP2, h, dite_false]; exact bounded_zero _
  let A : Fin (k + D_one_pos) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (D_one_pos + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        cP2 (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -cP2 (l - b) else 0) i
  have hAStep : ∀ l i, Bounded2 (k + D_one_pos + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + D_one_pos) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + D_one_pos by omega).trans Nat.lt_two_pow_self.le
        exact polynomial_bound_mono (by omega) (bounded_mul44 (hcPBounded _) (bounded_c_of_nat_abs_le _ habs))
      · exact bounded_zero _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact polynomial_bound_mono (by omega) (bounded_neg2 (hcPBounded _))
      · exact bounded_zero _
  have hComponents : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + D_one_pos)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (polynomialOfCoeffs3 (fun a => x (Sum.inl a)) * derivative Δ -
          polynomialOfCoeffs3 (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [coeff_mul_derivative_sub_mul, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [hGenCond, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [hGenCond, mul_comm]
      · simp
  have hEvalZero : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + D_one_pos ≤ l →
      (polynomialOfCoeffs3 (fun a => x (Sum.inl a)) * derivative Δ -
          polynomialOfCoeffs3 (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [coeff_mul_derivative_sub_mul]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (monic_radical Δ).coeff_natDegree
  have hWitness : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [hComponents]
    have e1 : polynomialOfCoeffs3 (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      poly_of_coeffs_eq_self r (Or.inr (by omega))
    have e2 : polynomialOfCoeffs3 (fun b : Fin k => v (Sum.inr b)) = w := poly_of_coeffs_eq_self w hWDegree
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have hPolyBound4 : polynomialOfCoeffs3 (fun a => x (Sum.inl a)) * derivative Δ =
        polynomialOfCoeffs3 (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + D_one_pos
      · rw [show l = ((⟨l, hl⟩ : Fin (k + D_one_pos)) : ℕ) from rfl, ← hComponents x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact hEvalZero x l (by omega)
    have hdvd := radical_dvd_of_mul_derivative_eq Δ _ _ hPolyBound4
    have hr0 : polynomialOfCoeffs3 (fun a => x (Sum.inl a)) = 0 := by
      by_contra hNonzero
      have h1 : k ≤ (polynomialOfCoeffs3 (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd hNonzero
      have h2 : (polynomialOfCoeffs3 (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        natDegree_poly_of_coeffs_le (fun a => x (Sum.inl a))
      have h3 : (polynomialOfCoeffs3 (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [coeff_polynomial_of_coeffs3]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (polynomialOfCoeffs3 (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact hNonzero (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have hqPos2 : polynomialOfCoeffs3 (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at hPolyBound4
      exact (mul_eq_zero.mp hPolyBound4.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [coeff_polynomial_of_coeffs3, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) hqPos2
      simpa [coeff_polynomial_of_coeffs3, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (D_one_pos + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (D_one_pos + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : D_one_pos + 1 ≤ D + 1)
  have hC : PolynomialLinearSystemHeight.linearSystemHeightFactor (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + D_one_pos + 1) ≤
      PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact linear_system_height_factor_mono (by omega) (by omega)
  have hpos : 0 ≤ (PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := ht_normalized_kernel_coord_le A hAStep z v i₀ hv₀ hWitness huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ht_zero]
    exact hpos

end Bounds17

end ArithmeticResults.Curves2.RadicalCoefficientBounds
