import Mathlib.Data.Finsupp.Interval
import RationalAbc.Certificates.Bidegree
import RationalAbc.Auxiliary.Vanishing

/-!
# What repeated Witt differentiation costs

Computing the I-th derivative of the J-th derivative amounts to
expanding Q(x + η + ζ) in two ways. Every derivative that occurs has
slot degrees equal to the sum of the slot degrees of I and J. The
same addition law holds for their normalized weights.

This controls both kinds of bounds in the certificate. Differentiation
lowers each degree bound by the corresponding weight. At a test point,
the permitted vanishing loss increases by (e + m + 1) times the weight.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

section Composition

-- Project 11 · P.M44118 · lines 12–13
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

-- Project 11 · P.M44118 · lines 91–106
private theorem map_wittVariables {A B : Type} [CommRing A] [CommRing B]
    (f : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep)
    (hf : ∀ v, f (X v) = X v) : mapFamily f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [mapFamily, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj, hf]
  · simp [wittVariables, hj]

omit [Fact p.Prime] in
private theorem evalWitt_variables_extend (Q : WittCoordinatePolynomial K dep) :
    evalWitt K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : evalWitt K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, Coord.coeff_index, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

-- Project 11 · P.M44118 · lines 142–155
-- Extracting the coefficient in η commutes with evaluating x.
theorem evalWitt_derivative (x : WittFamily p ι S) (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) :
    (evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x + wittVariables p dep S) Q).coeff I =
      evalWitt K dep x (wittDerivative p K I Q) := by
  have h : mapAlgHom (evalWitt K dep x) (expandAtSum p dep K Q) =
      evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x + wittVariables p dep S) Q := by
    rw [expandAtSum, map_evalWitt, mapFamily_add, mapFamily_comp,
      map_wittVariables (A := WittCoordinatePolynomial K dep) (B := S) _ fun v => by
        rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [mapFamily, mapFamily, WittVector.map_coeff, WittVector.map_coeff, Coord.coeff_lt_depth hj]
    exact (map_C _ _).trans (congrArg C (evalWitt_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

-- Project 11 · P.M44118 · lines 171–197 · adapted
-- Name the three polynomial rings locally to distinguish the successive increments.
-- The product rule is convolution in the expansion variable.
theorem derivative_mul [DecidableEq ι] (I : WittMultiIndex dep) (Q R : WittCoordinatePolynomial K dep) :
    wittDerivative p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, wittDerivative p K q.1 Q * wittDerivative p K q.2 R := by
  rw [wittDerivative_eq_coeff, map_mul, coeff_mul]
  rfl

theorem support_derivative [DecidableEq ι] {I a : WittMultiIndex dep}
    {Q : WittCoordinatePolynomial K dep} (ha : a ∈ (wittDerivative p K I Q).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  exact support_expand_coeff ha

-- At fixed slot degrees, every exponent is bounded, so the set of possible indices is finite.
theorem finite_slotDegree [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : WittMultiIndex dep | slotDegree p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : WittCoordIdx dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : WittCoordIdx dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

-- Expand first in the combined increment η + ζ, then extract the two coefficients.
private theorem derivative_derivative_sum (I J : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep)
    {s : Finset (WittMultiIndex dep)} (hs : (expandAtSum p dep K Q).support ⊆ s) :
    wittDerivative p K I (wittDerivative p K J Q) =
      ∑ L ∈ s, (wittDerivative p K J (monomial L 1)).coeff I • wittDerivative p K L Q := by
  let Base := WittCoordinatePolynomial K dep
  let First := WittCoordinatePolynomial Base dep
  let Second := WittCoordinatePolynomial First dep
  have hw : ∀ R : Base, evalWitt K dep
      (mapFamily (C : First →+* Second)
        (mapFamily (C : Base →+* First) (wittVariables p dep K))) R = C (C R) := fun R => by
    rw [mapFamily_comp]
    have h := map_evalWitt (IsScalarTower.toAlgHom K Base Second) (wittVariables p dep K) R
    rw [evalWitt_variables] at h
    exact h.symm
  -- Associativity of Witt addition identifies the two expansions.
  rw [wittDerivative_eq_coeff I, expandAtSum, ← evalWitt_derivative, mapFamily_add, add_assoc,
    evalWitt_add _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, evalWitt_derivative, evalWitt_variables_extend,
    coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

-- Project 11 · P.M44118 · lines 213–226
-- Remove all L of the wrong slot degrees. The remaining index set is independent of Q.
theorem derivative_comp [Finite ι] [DecidableEq ι] (I J : WittMultiIndex dep) :
    wittDerivative p K I * wittDerivative p K J =
      ∑ L ∈ (finite_slotDegree (p := p) (slotDegree p I + slotDegree p J)).toFinset,
        (wittDerivative p K J (monomial L 1)).coeff I • wittDerivative p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    derivative_derivative_sum I J Q
      (s := (finite_slotDegree (p := p) (slotDegree p I + slotDegree p J)).toFinset ∪
        (expandAtSum p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  -- A nonzero coefficient forces the required degree equation by support_derivative.
  have h0 : (wittDerivative p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := support_derivative (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

end Composition

section Weight

-- Project 11 · P.M28137 · lines 11–13
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem prime_cast_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

-- Project 11 · P.M28137 · lines 23–26
omit [Fact p.Prime] in
theorem indexWeight_sum_support (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

-- Project 11 · P.M28137 · lines 46–47
theorem coordWeight_pos (v : WittCoordIdx dep) : 0 < coordWeight p v := by
  exact div_pos (pow_pos prime_cast_pos _) (pow_pos prime_cast_pos _)

-- Project 11 · P.M28137 · lines 52–54
theorem indexWeight_nonneg {ω : ι → ℝ} (h : ∀ l, 0 ≤ ω l) (a : WittMultiIndex dep) : 0 ≤ indexWeight p ω a := by
  rw [indexWeight_sum_support]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (h _) (coordWeight_pos v).le)

-- Project 11 · P.M28137 · lines 88–88
variable {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q R : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 96–100
theorem support_product {a : WittMultiIndex dep} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩

-- Project 11 · P.M28137 · lines 117–120
theorem exactWeight_mul (h : Q ∈ exactWeight p dep K ω γ) (h' : R ∈ exactWeight p dep K ω γ') :
    Q * R ∈ exactWeight p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (indexWeight_add ω b c).trans
    (congrArg₂ (· + ·) (mem_exactWeight_iff.1 h b hb) (mem_exactWeight_iff.1 h' c hc))

-- Project 11 · P.M28137 · lines 152–159
variable [Fintype ι] [DecidableEq ι]

-- The joint degree identity applies to every choice of slot weights.
private theorem weight_of_derivative_term {I a : WittMultiIndex dep}
    (ha : a ∈ (wittDerivative p K I Q).support) (ω : ι → ℝ) :
    ∃ b ∈ Q.support, indexWeight p ω a = indexWeight p ω b - indexWeight p ω I := by
  obtain ⟨b, hb, e⟩ := support_derivative ha
  refine ⟨b, hb, eq_sub_of_add_eq ?_⟩
  simp only [indexWeight_eq_sum, e, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun l _ => by push_cast; ring

-- Project 11 · P.M28137 · lines 181–188
theorem derivative_weightAtMost (I : WittMultiIndex dep) (h : Q ∈ weightAtMost p dep K ω γ) :
    wittDerivative p K I Q ∈ weightAtMost p dep K ω (γ - indexWeight p ω I) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_derivative_term ha ω
  linarith [mem_weightAtMost_iff.1 h b hb]

theorem derivative_exactWeight (I : WittMultiIndex dep) (h : Q ∈ exactWeight p dep K ω γ) :
    wittDerivative p K I Q ∈ exactWeight p dep K ω (γ - indexWeight p ω I) := by
  refine mem_exactWeight_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_derivative_term ha ω
  rw [e, mem_exactWeight_iff.1 h b hb]

end Weight

section Vanishing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {s s' : ℝ}
  {P : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}

-- Project 11 · P.M01690 · lines 43–50
omit [Fact p.Prime] in
private theorem mem_supportLowerBound_iff {Q : WittCoordinatePolynomial K (constantDepth 3 (m + 1))} :
    Q ∈ supportLowerBound p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (vanishingCoord m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem weaken_support {Q : WittCoordinatePolynomial K (constantDepth 3 (m + 1))}
    (h : Q ∈ supportLowerBound p K m s) (hs : s' ≤ s) :
    Q ∈ supportLowerBound p K m s' :=
  mem_supportLowerBound_iff.2 fun a ha => hs.trans (mem_supportLowerBound_iff.1 h a ha)

-- Project 11 · P.M01690 · lines 94–105
-- Test the derivative against every further derivative J.
theorem derivative_vanishingConditions {v : Fin 3} {e : ℕ} {g : ℝ}
    (h : P ∈ vanishingConditions p K m v e g) (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    wittDerivative p K I P ∈ vanishingConditions p K m v e (g - (e + m + 1) * indexWeight p 1 I) := by
  refine mem_vanishingConditions_iff.2 fun J => ?_
  rw [← Module.End.mul_apply, derivative_comp, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (weaken_support (mem_vanishingConditions_iff.1 h L) (le_of_eq ?_))
  -- All summands pay the same loss because their degrees add slot by slot.
  have hDegrees : slotDegree p L = slotDegree p J + slotDegree p I := by simpa using hL
  have hWeight : indexWeight p 1 L = indexWeight p 1 J + indexWeight p 1 I := by
    simp only [indexWeight_eq_sum, hDegrees, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hWeight]; ring

end Vanishing

end RationalAbcReading.Certificates
