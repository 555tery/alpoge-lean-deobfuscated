/- Reading edition
Bounds the integral size of minpolyDiv coefficients and expresses elements through trace
pairings against a power basis, so that every element of the adjoined field admits a
bounded primitive element representation.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField
namespace PrimitiveRep

variable {s : ℕ}

theorem integral_size_zero2 (X b : ℕ) : HasComplexGrowthBound X b (0 : IntegralFunctionRing s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem integral_size_one {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : HasComplexGrowthBound X b (1 : IntegralFunctionRing s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem integral_size_sum_range (hH : ComplexGrowthBoundProperties) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → IntegralFunctionRing s)
    (hf : ∀ i < n, HasComplexGrowthBound X h (f i)) : HasComplexGrowthBound X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using integral_size_zero2 X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem integral_size_pow (hH : ComplexGrowthBoundProperties) {X b : ℕ} (hX : 2 ≤ X) {y : IntegralFunctionRing s} (hy : HasComplexGrowthBound X b y) (k : ℕ) :
    HasComplexGrowthBound X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using integral_size_one (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem integralSize_minpolyDiv_coeff (hH : ComplexGrowthBoundProperties) {X a b : ℕ} (hX : 2 ≤ X) {Θ : IntegralFunctionRing s}
    (hΘ : HasComplexGrowthBound X b Θ) (hw : ∀ k, Small2 X a ((minpoly (IntegerPolynomialRing s) Θ).coeff k)) (i : ℕ) :
    HasComplexGrowthBound X ((minpoly (IntegerPolynomialRing s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (IntegerPolynomialRing s) Θ).coeff i) := by
  have hint : IsIntegral (IntegerPolynomialRing s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ i + k →
      HasComplexGrowthBound X (k * (a + b + 1)) ((minpolyDiv (IntegerPolynomialRing s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact integral_size_zero2 X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem minpolyDiv_map_of_injective {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem eq_sum_trace_minpolyDiv_smul_gen {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev doubleLowerThreshold (Θ : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s := (Θ : FunctionFieldAlgebraicClosure s)

theorem minpolyDiv_coeff_eq_frac_version (Θ : IntegralFunctionRing s) (i : ℕ) :
    (((minpolyDiv (IntegerPolynomialRing s) Θ).coeff i : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      (((minpolyDiv (RationalFunctionField4 s) (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ))).coeff i : (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯) :
        FunctionFieldAlgebraicClosure s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (minpolyDiv_map_of_injective (IntegralFunctionRing s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (minpolyDiv_map_of_injective ((RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (IntegerPolynomialRing s) (doubleLowerThreshold Θ) = minpolyDiv (RationalFunctionField4 s) (doubleLowerThreshold Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := RationalFunctionField4 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem aeval_derivative_minpoly_eq_frac_version (Θ : IntegralFunctionRing s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) =
      ((Polynomial.aeval (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ))
        (Polynomial.derivative (minpoly (RationalFunctionField4 s) (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ)))) :
          (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯) : FunctionFieldAlgebraicClosure s) := by
  have e1 := Polynomial.aeval_algHom_apply (IntegralFunctionRing s).val Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯).val (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ))
    (Polynomial.derivative (minpoly (RationalFunctionField4 s) (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (IntegerPolynomialRing s) Θ = minpoly (IntegerPolynomialRing s) (doubleLowerThreshold Θ) :=
    (minpoly.algHom_eq (IntegralFunctionRing s).val Subtype.val_injective Θ).symm
  have rho_inv_mul_rho : minpoly (RationalFunctionField4 s) (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ)) = minpoly (RationalFunctionField4 s) (doubleLowerThreshold Θ) :=
    (minpoly.algHom_eq ((RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, rho_inv_mul_rho, minpoly.isIntegrallyClosed_eq_field_fractions' (RationalFunctionField4 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem derivative_mul_eq_sum_trace {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (eq_sum_trace_minpolyDiv_smul_gen pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem is_integral_over_int_poly_frac (Θ : IntegralFunctionRing s) : IsIntegral (RationalFunctionField4 s) (doubleLowerThreshold Θ) :=
  (Θ.2 : IsIntegral (IntegerPolynomialRing s) (doubleLowerThreshold Θ)).tower_top

theorem natDegree_minpoly_frac_eq (Θ : IntegralFunctionRing s) :
    (minpoly (RationalFunctionField4 s) (doubleLowerThreshold Θ)).natDegree = (minpoly (IntegerPolynomialRing s) Θ).natDegree := by
  have int : IsIntegral (IntegerPolynomialRing s) (doubleLowerThreshold Θ) := Θ.2
  have m : minpoly (IntegerPolynomialRing s) Θ = minpoly (IntegerPolynomialRing s) (doubleLowerThreshold Θ) :=
    (minpoly.algHom_eq (IntegralFunctionRing s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (RationalFunctionField4 s) int, (minpoly.monic int).natDegree_map]

theorem mul_minpoly_div_coeff_mul_mem_adjoin {Θ x y : IntegralFunctionRing s} (hx : (x : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯)
    (hy : (y : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (IntegerPolynomialRing s) Θ).coeff i * y : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ := by
  have hb : (((minpolyDiv (IntegerPolynomialRing s) Θ).coeff i : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ := by
    rw [minpolyDiv_coeff_eq_frac_version]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem derivative_mul_eq_sum_intPoly {Θ x y : IntegralFunctionRing s} (hx : (x : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯)
    (hy : (y : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯) {P : ℕ → IntegerPolynomialRing s}
    (hP : ∀ i, algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (P i) =
      Algebra.trace (RationalFunctionField4 s) (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ ⟨_, mul_minpoly_div_coeff_mul_mem_adjoin hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) Θ).natDegree, integralClosureInclusion (P i) * Θ ^ i := by
  haveI : FiniteDimensional (RationalFunctionField4 s) (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ := adjoin.finiteDimensional (is_integral_over_int_poly_frac Θ)
  have h := derivative_mul_eq_sum_trace (adjoin.powerBasis (is_integral_over_int_poly_frac Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (RationalFunctionField4 s) (adjoin.powerBasis (is_integral_over_int_poly_frac Θ)).gen).coeff i * ⟨y, hy⟩ :
      (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯) = ⟨_, mul_minpoly_div_coeff_mul_mem_adjoin hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : FunctionFieldAlgebraicClosure s => (x : FunctionFieldAlgebraicClosure s) * t * y) (minpolyDiv_coeff_eq_frac_version Θ i).symm)
  have dim : (adjoin.powerBasis (is_integral_over_int_poly_frac Θ)).dim = (minpoly (IntegerPolynomialRing s) Θ).natDegree :=
    natDegree_minpoly_frac_eq Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : FunctionFieldAlgebraicClosure s => t * y * x) (aeval_derivative_minpoly_eq_frac_version Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (IntegralFunctionRing s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem small_mono25 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Small2 X a P) (hab : a ≤ b) :
    Small2 X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def traceSizeBound (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def numeratorSizeBound (b : ℕ) : ℕ := 2 * (b * (traceSizeBound b + b * b + b) + b)

def primitiveRepBound (b : ℕ) : ℕ := (b + 1) * (b + traceSizeBound b + numeratorSizeBound b + b)

theorem primitive_rep_of_bound (hH : ComplexGrowthBoundProperties) (hC : PolynomialBoundsOfComplexGrowth) (hM : MinpolyAndComplementaryFactorBounds) {G : ℕ → ℕ}
    (hG : ∀ b, primitiveRepBound b ≤ G b) : BoundedCommonDenominatorRepresentation G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (RationalFunctionField4 s) (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ := adjoin.finiteDimensional (is_integral_over_int_poly_frac Θ)
  have rank : Module.finrank (RationalFunctionField4 s) (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ ≤ b := by
    rw [adjoin.finrank (is_integral_over_int_poly_frac Θ), natDegree_minpoly_frac_eq]
    exact hn
  have mono : ∀ {a c : ℕ} {y : IntegralFunctionRing s}, HasComplexGrowthBound X a y → a ≤ c → HasComplexGrowthBound X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : IntegralFunctionRing s}, HasComplexGrowthBound X a y → HasComplexGrowthBound X c y' → HasComplexGrowthBound X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, HasComplexGrowthBound X (traceSizeBound b) ((minpolyDiv (IntegerPolynomialRing s) Θ).coeff i) := fun i => by
    refine mono (integralSize_minpolyDiv_coeff hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (RationalFunctionField4 s) (doubleLowerThreshold Θ)) hX rank hΘ).1.2 i) ?_
    rw [traceSizeBound]
    gcongr
  have deriv : HasComplexGrowthBound X (traceSizeBound b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact integral_size_sum_range hH hX b _ fun i hi =>
      mul (quot i) (mono (integral_size_pow hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ)) : IntegralFunctionRing s) : FunctionFieldAlgebraicClosure s) ∈
      (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ := by
    rw [aeval_derivative_minpoly_eq_frac_version]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (IntegerPolynomialRing s) Θ)) ≠ 0 := fun h0 => by
    have h := aeval_derivative_minpoly_eq_frac_version Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (RationalFunctionField4 s) (AdjoinSimple.gen (RationalFunctionField4 s) (doubleLowerThreshold Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, hSignBound, hSize10, hSymForm⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : IntegralFunctionRing s) (h : ℕ), (x : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮doubleLowerThreshold Θ⟯ → HasComplexGrowthBound X h x →
      ∃ e : Polynomial (IntegerPolynomialRing s), SmallUnivariate X ((b + 1) * (h + traceSizeBound b + numeratorSizeBound b + b)) e ∧
        integralClosureInclusion ν * x = Polynomial.aeval Θ e := fun x h hx hStab2 => by
    choose P hP coordElem2 using fun i =>
      (hM X _ b s _ _ (mul_minpoly_div_coeff_mul_mem_adjoin hx hy' i) hX rank (mul (mul hStab2 (quot i)) hSymForm)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (IntegerPolynomialRing s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + traceSizeBound b + numeratorSizeBound b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (IntegerPolynomialRing s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine small_mono25 hX (hC X _ s (P k) hX (coordElem2 k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [coeffNatAbsSum5]⟩
    · rw [hν, derivative_mul_eq_sum_intPoly hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, hSignBound ne, small_mono25 hX (hC X _ s ν hX hSize10).2.2 (le_trans ?_ (hG b)), ?_, fun y hy hyPolar => ?_⟩
  · change numeratorSizeBound b + s * numeratorSizeBound b ≤ _
    rw [primitiveRepBound, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' hSymForm
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-integralClosureInclusion ν) * hν
  · obtain ⟨e, isFormula_set_eq, he⟩ := expand y b hy hyPolar
    exact ⟨e, ⟨isFormula_set_eq.1.trans (hG b), fun k => small_mono25 hX (isFormula_set_eq.2 k) (hG b)⟩, he⟩

end PrimitiveRep

theorem primitive_rep_eventually : RepresentationFromIntegralBounds := fun hH _ hC hM =>
  ⟨PrimitiveRep.primitiveRepBound, fun _ _ hG => PrimitiveRep.primitive_rep_of_bound hH hC hM hG⟩

end ArithmeticCore.UniformSelection.PolyNorms
