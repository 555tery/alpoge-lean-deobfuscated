/- Reading edition
Uses the irreducible polynomial X² − 3X + 1 to identify a torus section ideal with an
evaluation kernel and verifies radicality and an iterated derivation valuation condition.
-/

module
public import P.Consequences.I.IntegralDivisionAndCosetFiniteness
public import P.Consequences.G.GenericTorusAndIdentityEquations
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial SplitTorus TorusSurfaceExample ArithmeticCore.V.PairHeightApplications

namespace TorusQuadraticSection

section countable_saturation_internal
variable {t : ℕ}

theorem mem_of_pow_mem_of_ne_zero {L : Type} [Field L] (O : ValuationSubring L) {a : L} {n : ℕ} (hn : n ≠ 0)
    (h : a ^ n ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem restrict_coordinates_pow {L : Type} [Field L] (w : Fin t → Lˣ) (n : ℕ) : torusCoords (w ^ n) = fun l => torusCoords w l ^ n :=
  ext_by_coordinate_blocks (by simp) (fun i => by simp) fun i => by simp [inv_pow]

theorem smul_div_zero_eq_of_normalized {L : Type} [Field L] {c : L} (hc : c ≠ 0) (x : Fin (t + t + 1) → L) (hx : x 0 = 1)
    (l : Fin (t + t + 1)) : (c • x) l / (c • x) 0 = x l := by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx, mul_one, mul_div_cancel_left₀ _ hc]

end countable_saturation_internal

section divisor

def traceThreeEquation : MvPolynomial (Fin (1 + 1 + 1)) ℚ := X (unitIndex 0) + X (inverseIndex 0) - C 3 * X 0

theorem trace_three_equation_homogeneous : traceThreeEquation.IsHomogeneous 1 :=
  ((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_C_mul_X _ _)

private theorem exists_iterated_derivative_valuation_ge_one {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) (D : Derivation ℚ K K) (f : K) (c₀ c₁ c₂ : ℚ)
    (h : algebraMap ℚ K c₀ * f + algebraMap ℚ K c₁ * D f + algebraMap ℚ K c₂ * D (D f) = 1) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n D).foldr (fun D g => D g) f) := by
  by_contra hNonzero
  push_neg at hNonzero
  have hPointwise : ∀ (c : ℚ) (g : K), O.valuation g < 1 → O.valuation (algebraMap ℚ K c * g) < 1 := fun c g hg => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))) hg
  have h0 := hPointwise c₀ f (hNonzero 0)
  have h1 := hPointwise c₁ (D f) (hNonzero 1)
  have h2 := hPointwise c₂ (D (D f)) (hNonzero 2)
  have hlt := O.valuation.map_add_lt (O.valuation.map_add_lt h0 h1) h2
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem exists_generated_preimage (O : ValuationSubring (RationalFunctionField 1)) (hO : ∀ c : ℚ,
    algebraMap ℚ (RationalFunctionField 1) c ∈ O)
    {b : Fin (1 + 1 + 1)} (hb : b = 0 ∨ b = unitIndex 0 ∨ b = inverseIndex 0) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (eulerDerivation 1 0)).foldr (fun D g => D g)
      (aeval (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 b) traceThreeEquation)) := by
  set P := (variableUnit 1 0 : RationalFunctionField 1)
  have hP0 : P ≠ 0 := (variableUnit 1 0).ne_zero
  have hP : eulerDerivation 1 0 P = P := euler_derivation_variable 0
  have hQ : eulerDerivation 1 0 P⁻¹ = -P⁻¹ := euler_derivation_inv_variable 0
  have h3 : eulerDerivation 1 0 (3 : RationalFunctionField 1) = 0 := by
    simpa using (eulerDerivation 1 0).map_natCast 3
  have hf : aeval (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 b) traceThreeEquation =
      P / genericTorusCoordinates 1 b + P⁻¹ / genericTorusCoordinates 1 b - 3 * (1 / genericTorusCoordinates 1 b) := by
    simp only [traceThreeEquation, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, genericTorusCoordinates,
      restrict_coordinates_unit_index, restrict_coordinates_inverse_index, restrict_coordinates_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 0) traceThreeEquation = P + P⁻¹ - 3 := by
      rw [hf, show genericTorusCoordinates 1 0 = 1 from restrict_coordinates_zero _]
      ring
    rw [hf']
    refine exists_iterated_derivative_valuation_ge_one O hO _ _ (-1 / 3) 0 (1 / 3) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, h3, map_div₀, map_one, map_zero, map_ofNat]
    ring
  · have hf' : aeval (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 (unitIndex 0)) traceThreeEquation =
        1 + P⁻¹ * P⁻¹ - 3 * P⁻¹ := by
      rw [hf, show genericTorusCoordinates 1 (unitIndex 0) = P from restrict_coordinates_unit_index _ _, div_self hP0]
      ring
    rw [hf']
    refine exists_iterated_derivative_valuation_ge_one O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 (inverseIndex 0)) traceThreeEquation =
        P * P + 1 - 3 * P := by
      rw [hf, show genericTorusCoordinates 1 (inverseIndex 0) = P⁻¹ from restrict_coordinates_inverse_index _ _,
          div_self (inv_ne_zero hP0)]
      field_simp
    rw [hf']
    refine exists_iterated_derivative_valuation_ge_one O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, h3, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem trace_three_valuation_condition : (forms2 ℚ 1).HasValuationDerivativeWitness 0 (genericTorusCoordinates 1)
    (fun _ : Unit => traceThreeEquation) := by
  intro O b hO _ _
  have hb : b = 0 ∨ b = unitIndex 0 ∨ b = inverseIndex 0 := by
    rcases index_cases b with h | ⟨a, h⟩ | ⟨a, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h, Fin.fin_one_eq_zero a]))
    · exact Or.inr (Or.inr (by rw [h, Fin.fin_one_eq_zero a]))
  obtain ⟨n, hn⟩ := exists_generated_preimage O hO hb
  exact ⟨(), List.replicate n (eulerDerivation 1 0), fun D hD a' =>
    (List.eq_of_mem_replicate hD) ▸ form_value_euler_mem_rat_range 0 a', hn⟩

def traceThreeQuadratic : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1

theorem trace_three_quadratic_irreducible : Irreducible traceThreeQuadratic := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · have h : traceThreeQuadratic.natDegree = 2 := by unfold traceThreeQuadratic; compute_degree!
    rw [h]
    decide
  · have h : x ^ 2 - 3 * x + 1 = 0 := by simpa [traceThreeQuadratic] using hx
    have hsq : IsSquare (5 : ℚ) := ⟨2 * x - 3, by linear_combination (-4) * h⟩
    have h5 : IsSquare (5 : ℤ) := by simpa using (Rat.isSquare_iff.1 hsq).1
    obtain ⟨r, hr⟩ := h5
    have h1 : r ≤ 2 := by nlinarith
    have h2 : -2 ≤ r := by nlinarith
    interval_cases r <;> norm_num at hr

instance : Fact (Irreducible traceThreeQuadratic) := ⟨trace_three_quadratic_irreducible⟩

theorem root_mul_three_sub_root : AdjoinRoot.root traceThreeQuadratic * (3 - AdjoinRoot.root traceThreeQuadratic) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of traceThreeQuadratic) (AdjoinRoot.root traceThreeQuadratic)
      (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root traceThreeQuadratic
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [map_ofNat] at h
  linear_combination -h

def quadraticRootUnit : (AdjoinRoot traceThreeQuadratic)ˣ := Units.mkOfMulEqOne _ _ root_mul_three_sub_root

def quadraticPoint : Fin (1 + 1 + 1) → AdjoinRoot traceThreeQuadratic := torusCoords fun _ => quadraticRootUnit

theorem quadratic_point_zero : quadraticPoint 0 = 1 := restrict_coordinates_zero _

theorem quadratic_point_positive : quadraticPoint (unitIndex 0) = AdjoinRoot.root traceThreeQuadratic :=
    restrict_coordinates_unit_index _ _

theorem quadratic_point_negative : quadraticPoint (inverseIndex 0) = 3 - AdjoinRoot.root traceThreeQuadratic := by
  rw [quadraticPoint, restrict_coordinates_inverse_index]
  exact inv_eq_of_mul_eq_one_right root_mul_three_sub_root

def homogenizeAtZero (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : MvPolynomial (Fin (1 + 1 + 1)) ℚ :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X 0 ^ (p.totalDegree - d) * homogeneousComponent d p

theorem homogenize_with_is_homogeneous (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) :
    (homogenizeAtZero p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have h := ((isHomogeneous_X ℚ (0 : Fin (1 + 1 + 1))).pow (p.totalDegree - d)).mul
    (homogeneousComponent_isHomogeneous d p)
  rwa [one_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))] at h

theorem aeval_homogenize_at_zero_of_coord_eq_one {L : Type} [CommRing L] [Algebra ℚ L] {x : Fin (1 + 1 + 1) → L} (hx : x 0 = 1)
    (p : MvPolynomial (Fin (1 + 1 + 1)) ℚ) : aeval x (homogenizeAtZero p) = aeval x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [homogenizeAtZero, map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]

theorem quadratic_vanish_of_generic_vanish {p : MvPolynomial (Fin (1 + 1 + 1)) ℚ} (hp : aeval (genericTorusCoordinates 1) p = 0) :
    aeval quadraticPoint p = 0 := by
  have h : aeval (genericTorusCoordinates 1) (homogenizeAtZero p) = 0 := by
    rw [aeval_homogenize_at_zero_of_coord_eq_one (x := genericTorusCoordinates 1) (restrict_coordinates_zero _), hp]
  rw [← aeval_homogenize_at_zero_of_coord_eq_one (x := quadraticPoint) quadratic_point_zero]
  exact vanish_of_generic_torus_vanish (homogenize_with_is_homogeneous p) h _

theorem quadratic_point_trace_three : aeval quadraticPoint traceThreeEquation = 0 := by
  simp only [traceThreeEquation, map_add, map_sub, map_mul, aeval_X, aeval_C, map_ofNat, quadratic_point_zero,
    quadratic_point_positive, quadratic_point_negative]
  ring

abbrev traceThreeSectionIdeal : Ideal (MvPolynomial (Fin (1 + 1 + 1)) ℚ) :=
  RingHom.ker (aeval (R := ℚ) (genericTorusCoordinates 1)) ⊔ Ideal.span {traceThreeEquation}

theorem section_ideal_le_quadratic_ker : traceThreeSectionIdeal ≤ RingHom.ker (aeval (R := ℚ) quadraticPoint) :=
  sup_le (fun _ hp => RingHom.mem_ker.2 (quadratic_vanish_of_generic_vanish (RingHom.mem_ker.1 hp)))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (RingHom.mem_ker.2 quadratic_point_trace_three)))

def quadraticCoordinatePoly (l : Fin (1 + 1 + 1)) : Polynomial ℚ :=
  if l = unitIndex 0 then Polynomial.X else if l = inverseIndex 0 then 3 - Polynomial.X else 1

theorem quadratic_ker_le_section_ideal : RingHom.ker (aeval (R := ℚ) quadraticPoint) ≤ traceThreeSectionIdeal := by
  intro p hp
  rw [RingHom.mem_ker] at hp
  let σ : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (1 + 1 + 1)) ℚ := Polynomial.aeval (X (unitIndex 0))
  let m := Ideal.Quotient.mk traceThreeSectionIdeal
  have hKer : ∀ q, aeval (genericTorusCoordinates 1) q = 0 → m q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (RingHom.mem_ker.2 hq))
  have hg0 : genericTorusCoordinates 1 0 = 1 := restrict_coordinates_zero _
  have hgu : genericTorusCoordinates 1 (unitIndex 0) = variableUnit 1 0 := restrict_coordinates_unit_index _ _
  have hgEq : genericTorusCoordinates 1 (inverseIndex 0) = (variableUnit 1 0 : RationalFunctionField 1)⁻¹ :=
      restrict_coordinates_inverse_index _ _
  have h0 : m (X 0) = 1 := by
    have := hKer (X 0 - 1) (by simp [hg0])
    rwa [map_sub, map_one, sub_eq_zero] at this
  have huv : m (X (unitIndex 0)) * m (X (inverseIndex 0)) = 1 := by
    have := hKer (X (unitIndex 0) * X (inverseIndex 0) - 1) (by simp [hgu, hgEq, (variableUnit 1 0).ne_zero])
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
  have hs : m (X (unitIndex 0)) + m (X (inverseIndex 0)) - 3 * m (X 0) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl) : traceThreeEquation ∈ traceThreeSectionIdeal)
    rwa [traceThreeEquation, show (C 3 : MvPolynomial (Fin (1 + 1 + 1)) ℚ) = 3 from map_ofNat C 3, map_sub, map_add,
      map_mul, map_ofNat] at this
  have hLimit4 : (Ideal.Quotient.mkₐ ℚ traceThreeSectionIdeal).comp (σ.comp (aeval quadraticCoordinatePoly)) =
      Ideal.Quotient.mkₐ ℚ traceThreeSectionIdeal := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hvu : inverseIndex (0 : Fin 1) ≠ unitIndex 0 := by decide
    rcases index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, aeval_X, quadraticCoordinatePoly, if_neg (unit_index_ne_zero 0).symm,
        if_neg (inverse_index_ne_zero 0).symm, map_one, Ideal.Quotient.mkₐ_eq_mk]
      exact h0.symm
    · obtain rfl := Fin.fin_one_eq_zero i
      simp [σ, quadraticCoordinatePoly]
    · obtain rfl := Fin.fin_one_eq_zero i
      have hc : quadraticCoordinatePoly (inverseIndex 0) = 3 - Polynomial.X := by simp [quadraticCoordinatePoly, hvu]
      simp only [AlgHom.comp_apply, aeval_X, hc, Ideal.Quotient.mkₐ_eq_mk, σ, map_sub, map_ofNat, Polynomial.aeval_X]
      linear_combination -hs - 3 * h0
  have hp' : m p = m (σ (aeval quadraticCoordinatePoly p)) := by
    have := congrArg (fun f => f p) hLimit4
    simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using this.symm
  have hσ : ∀ q, aeval quadraticPoint (σ q) = AdjoinRoot.mk traceThreeQuadratic q := fun q => by
    change aeval quadraticPoint (Polynomial.aeval (X (unitIndex 0)) q) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, quadratic_point_positive]
    exact AdjoinRoot.aeval_eq q
  have hdiff : aeval quadraticPoint (p - σ (aeval quadraticCoordinatePoly p)) = 0 :=
    RingHom.mem_ker.1 (section_ideal_le_quadratic_ker (Ideal.Quotient.eq.1 hp'))
  rw [map_sub, hp, zero_sub, neg_eq_zero, hσ, AdjoinRoot.mk_eq_zero] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have hq : m (σ traceThreeQuadratic) = 0 := by
    simp only [traceThreeQuadratic, σ, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat,
      map_one]
    linear_combination m (X (unitIndex 0)) * hs - huv + 3 * m (X (unitIndex 0)) * h0
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [hp', hr, map_mul, map_mul, hq, zero_mul]

theorem trace_three_section_radical : (forms2 ℚ 1).KernelSpanIsRadical (genericTorusCoordinates 1) traceThreeEquation := by
  intro b hb _
  obtain rfl := boundary_indices_empty_iff.1 hb
  have hξ : (fun l => genericTorusCoordinates 1 l / genericTorusCoordinates 1 0) = genericTorusCoordinates 1 := by
    funext l
    rw [show genericTorusCoordinates 1 0 = 1 from restrict_coordinates_zero _, div_one]
  rw [hξ]
  change traceThreeSectionIdeal.IsRadical
  rw [le_antisymm section_ideal_le_quadratic_ker quadratic_ker_le_section_ideal]
  exact (RingHom.ker_isPrime _).isRadical

end divisor

end TorusQuadraticSection

open TorusQuadraticSection in
theorem group_property_of_torus_equiv (k : Type) [Field k] (t : ℕ) (G : (forms2 k t).importedGroupLaw)
    (hG : ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.RationalPoint2 L ≃+ Additive (Fin t → Lˣ),
      ∀ P w, e P = .ofMul w ↔ P.Has2 (torusCoords w)) : G.integralDivision := by
  refine ⟨∅, fun L _ _ O _ n P x y hn hx hy ⟨o, ho, _, hY5⟩ => ?_⟩
  obtain rfl := boundary_indices_empty_iff.1 ho
  obtain ⟨e, he⟩ := hG L
  have hP : P.Has2 (torusCoords (Additive.toMul (e P))) := (he P _).1 rfl
  have hLogBound : (n • P).Has2 (torusCoords (Additive.toMul (e P) ^ n)) :=
    (he _ _).1 (by rw [map_nsmul, ofMul_pow, ofMul_toMul])
  obtain ⟨c, hc, rfl⟩ := hP.exists_finite_approx_smul hx
  obtain ⟨d, hd, rfl⟩ := hLogBound.exists_finite_approx_smul hy
  refine ⟨0, boundary_indices_empty_iff.2 rfl, by simpa using hc, fun l => ?_⟩
  have hl := hY5 l
  rw [smul_div_zero_eq_of_normalized hd _ (restrict_coordinates_zero _), restrict_coordinates_pow] at hl
  rw [smul_div_zero_eq_of_normalized hc _ (restrict_coordinates_zero _)]
  exact mem_of_pow_mem_of_ne_zero O hn hl

open TorusQuadraticSection in
theorem exists_torus_curve_witness : ∃ ξ : Fin (1 + 1 + 1) → RationalFunctionField 1, (forms2 ℚ 1).IsGenericPoint2 0 ξ ∧
    traceThreeEquation.IsHomogeneous 1 ∧ (forms2 ℚ 1).KernelSpanIsRadical ξ traceThreeEquation ∧
    (forms2 ℚ 1).HasValuationDerivativeWitness 0 ξ (fun _ : Unit => traceThreeEquation) :=
  ⟨genericTorusCoordinates 1, generic_torus_is_generic_point 1, trace_three_equation_homogeneous,
      trace_three_section_radical, trace_three_valuation_condition⟩

end ArithmeticResults.LogCotangent2
