/- Reading edition
Constructs a generic torus point and linear equations cutting out the identity, then
verifies a transcendence degree bound in dimension two and a valuation condition using
Euler derivations.
-/

module
public import P.Consequences.L.LogFormGenericityAndHeightStatements
public import P.Consequences.S.SplitTorusLogarithmicForms
public import P.Vojta.R.RationalFunctionFieldDerivations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial SplitTorus ArithmeticCore.V.PairHeightApplications

namespace TorusSurfaceExample
variable {t : ℕ}

private theorem aeval_smul_of_is_homogeneous3 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

variable (t) in
def variableUnit (a : Fin t) : (RationalFunctionField t)ˣ :=
  Units.mk0 (algebraMap (MvPolynomial (Fin t) ℚ) (RationalFunctionField t) (X a))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero a))

theorem coe_variable_unit (a : Fin t) :
    (variableUnit t a : RationalFunctionField t) = algebraMap (MvPolynomial (Fin t) ℚ) (RationalFunctionField t) (X a) := rfl

variable (t) in
def genericTorusCoordinates : Fin (t + t + 1) → RationalFunctionField t := torusCoords (variableUnit t)

variable (t) in
def clearedTorusCoordinates : Fin (t + t + 1) → MvPolynomial (Fin t) ℚ :=
  Fin.cons (∏ i, X i) (Fin.append (fun i => X i * ∏ j, X j) fun i => ∏ j ∈ Finset.univ.erase i, X j)

theorem aeval_cleared_torus_coordinates {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    (fun l => aeval (fun i => (w i : L)) (clearedTorusCoordinates t l)) = (∏ i, (w i : L)) • torusCoords w := by
  refine ext_by_coordinate_blocks ?_ (fun i => ?_) fun i => ?_
  · simp [clearedTorusCoordinates, map_prod]
  · rw [Pi.smul_apply, restrict_coordinates_unit_index, smul_eq_mul]
    simp [clearedTorusCoordinates, unitIndex, map_prod, mul_comm]
  · rw [Pi.smul_apply, restrict_coordinates_inverse_index, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [clearedTorusCoordinates, inverseIndex, Fin.cons_succ, Fin.append_right, map_prod, aeval_X]
    field_simp

theorem vanish_of_generic_torus_vanish {q : MvPolynomial (Fin (t + t + 1)) ℚ} {m : ℕ} (hq : q.IsHomogeneous m)
    (h : aeval (genericTorusCoordinates t) q = 0) {L : Type} [Field L] [Algebra ℚ L] (w : Fin t → Lˣ) :
    aeval (torusCoords w) q = 0 := by
  have hM : aeval (clearedTorusCoordinates t) q = 0 := by
    refine (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin t) ℚ) (RationalFunctionField t))).1 ?_
    have h1 := comp_aeval_apply (clearedTorusCoordinates t) (IsScalarTower.toAlgHom ℚ _ (RationalFunctionField t)) q
    have h2 : ∀ p, IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin t) ℚ) (RationalFunctionField t) p =
        aeval (fun i => (variableUnit t i : RationalFunctionField t)) p := fun p => by
      conv_lhs => rw [← aeval_X_left_apply p]
      exact comp_aeval_apply X _ p
    simp only [IsScalarTower.coe_toAlgHom'] at h1 h2
    rw [h1]
    simp only [h2]
    rw [aeval_cleared_torus_coordinates, aeval_smul_of_is_homogeneous3 hq, ← genericTorusCoordinates, h, mul_zero]
  have h3 := comp_aeval_apply (clearedTorusCoordinates t) (aeval fun i => (w i : L)) q
  rw [hM, map_zero, aeval_cleared_torus_coordinates, aeval_smul_of_is_homogeneous3 hq] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (w i).ne_zero))

private theorem map_mem_adjoin_generic_coordinates (p : MvPolynomial (Fin t) ℚ) :
    algebraMap (MvPolynomial (Fin t) ℚ) (RationalFunctionField t) p ∈
      IntermediateField.adjoin ℚ (Set.range (genericTorusCoordinates t)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨unitIndex i, by simp [genericTorusCoordinates, coe_variable_unit]⟩)

variable (t) in
theorem generic_torus_is_generic_point : (forms2 ℚ t).IsGenericPoint2 0 (genericTorusCoordinates t) := by
  refine ⟨(in_chart_iff (k := ℚ)).2 ⟨rfl, restrict_coordinates_zero _, aeval_equations_restrict_coords _⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin t) ℚ) z
    exact div_mem (map_mem_adjoin_generic_coordinates p) (map_mem_adjoin_generic_coordinates q)
  · intro L _ _ P q m hq h
    obtain ⟨u, _, hu⟩ := (has_coords_change_point_equiv P).exists_finite_approx_smul (importedLogForms.RationalPoint2.has_rep P)
    rw [hu, aeval_smul_of_is_homogeneous3 hq, vanish_of_generic_torus_vanish hq h, mul_zero]

variable (t) in
def identityEquation (a : Fin t) : MvPolynomial (Fin (t + t + 1)) ℚ := X (unitIndex a) + X (inverseIndex a) - X 0 - X 0

theorem identity_equation_homogeneous (a : Fin t) : (identityEquation t a).IsHomogeneous 1 :=
  (((isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)).sub (isHomogeneous_X ℚ _)

theorem unit_eq_one_of_identity_equations {L : Type} [Field L] [Algebra ℚ L] {w : Fin t → Lˣ}
    (h : ∀ a, aeval (torusCoords w) (identityEquation t a) = 0) (a : Fin t) : (w a : L) = 1 := by
  have key : ((w a : L) - 1) ^ 2 = (w a : L) * aeval (torusCoords w) (identityEquation t a) := by
    simp only [identityEquation, map_add, map_sub, aeval_X, restrict_coordinates_unit_index,
        restrict_coordinates_inverse_index, restrict_coordinates_zero]
    rw [mul_sub, mul_sub, mul_add, mul_inv_cancel₀ (w a).ne_zero]
    ring
  rw [h a, mul_zero] at key
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 key)

theorem identity_equations_trdeg_drop_two : (forms2 ℚ 2).BaseLocusCodimensionAtLeastTwo (RationalFunctionField 2)
    (identityEquation 2) := by
  intro L _ _ b x hx hσ
  obtain ⟨rfl, h0, he⟩ := (in_chart_iff (k := ℚ)).1 hx
  obtain ⟨w, rfl⟩ := exists_units_of_normalized_coords he h0
  have hw := unit_eq_one_of_identity_equations hσ
  have hbot : IntermediateField.adjoin ℚ (Set.range (torusCoords w)) = ⊥ := by
    refine le_bot_iff.1 (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : torusCoords w l = 1 := by
      rcases index_cases l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp [hw]
    rw [hl]
    exact one_mem _
  letI : Algebra ℚ (IntermediateField.adjoin ℚ (Set.range (torusCoords w))) :=
    (IntermediateField.adjoin ℚ (Set.range (torusCoords w))).algebra'
  have halg : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ (Set.range (torusCoords w))) := by
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ (⊥ : IntermediateField ℚ L) := hbot ▸ y.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hy
    have hBnd : y = algebraMap ℚ _ q := Subtype.ext (by rw [← hq]; rfl)
    rw [hBnd]
    exact isAlgebraic_algebraMap q
  rw [trdeg_eq_zero_iff.2 halg, zero_add]
  have hind : AlgebraicIndependent ℚ (fun i : Fin 2 => (variableUnit 2 i : RationalFunctionField 2)) :=
    (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (RationalFunctionField 2)) (IsFractionRing.injective _ _)
  simpa using hind.cardinalMk_le_trdeg

variable (t) in
def eulerDerivation (a : Fin t) : Derivation ℚ (RationalFunctionField t) (RationalFunctionField t) :=
  (variableUnit t a : RationalFunctionField t) • partialDerivBasis t a

theorem euler_derivation_variable (a : Fin t) : eulerDerivation t a (variableUnit t a) = variableUnit t a := by
  rw [eulerDerivation, Derivation.smul_apply, coe_variable_unit, partial_deriv_basis_X, if_pos rfl, smul_eq_mul, mul_one]

theorem euler_derivation_inv_variable (a : Fin t) :
    eulerDerivation t a (variableUnit t a : RationalFunctionField t)⁻¹ = -(variableUnit t a : RationalFunctionField t)⁻¹ := by
  have h0 := (variableUnit t a).ne_zero
  rw [Derivation.leibniz_inv, euler_derivation_variable, smul_eq_mul]
  field_simp

theorem form_value_euler_mem_rat_range (a a' : Fin t) :
    (forms2 ℚ t).value2 a' 0 (genericTorusCoordinates t) (eulerDerivation t a) ∈ (algebraMap ℚ (RationalFunctionField t)).range := by
  rw [genericTorusCoordinates, value_torus_coords_eq_log_derivative, eulerDerivation, Derivation.smul_apply]
  simp only [coe_variable_unit, partial_deriv_basis_X, smul_eq_mul]
  split_ifs with h
  · subst h
    exact ⟨1, by rw [map_one, mul_one, ← coe_variable_unit, inv_mul_cancel₀ (variableUnit t a').ne_zero]⟩
  · exact ⟨0, by simp⟩

private theorem exists_iterate_valuation_ge_one {K : Type} [Field K] [Algebra ℚ K] (O : ValuationSubring K)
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

theorem exists_generated_preimage (O : ValuationSubring (RationalFunctionField t)) (hO : ∀ c : ℚ,
    algebraMap ℚ (RationalFunctionField t) c ∈ O)
    (a : Fin t) {b : Fin (t + t + 1)} (hb : b = 0 ∨ b = unitIndex a ∨ b = inverseIndex a) :
    ∃ n, 1 ≤ O.valuation ((List.replicate n (eulerDerivation t a)).foldr (fun D g => D g)
      (aeval (fun l => genericTorusCoordinates t l / genericTorusCoordinates t b) (identityEquation t a))) := by
  set P := (variableUnit t a : RationalFunctionField t)
  have hP0 : P ≠ 0 := (variableUnit t a).ne_zero
  have hP : eulerDerivation t a P = P := euler_derivation_variable a
  have hQ : eulerDerivation t a P⁻¹ = -P⁻¹ := euler_derivation_inv_variable a
  have hf : aeval (fun l => genericTorusCoordinates t l / genericTorusCoordinates t b) (identityEquation t a) =
      P / genericTorusCoordinates t b + P⁻¹ / genericTorusCoordinates t b - 1 / genericTorusCoordinates t b -
          1 / genericTorusCoordinates t b := by
    simp only [identityEquation, map_add, map_sub, aeval_X, genericTorusCoordinates, restrict_coordinates_unit_index,
        restrict_coordinates_inverse_index, restrict_coordinates_zero]
    rfl
  rcases hb with rfl | rfl | rfl
  · have hf' : aeval (fun l => genericTorusCoordinates t l / genericTorusCoordinates t 0) (identityEquation t a) = P + P⁻¹ - 1 - 1 := by
      rw [hf, genericTorusCoordinates, restrict_coordinates_zero, div_one, div_one, div_one]
    rw [hf']
    refine exists_iterate_valuation_ge_one O hO _ _ (-1 / 2) 0 (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, hP, hQ, Derivation.map_one_eq_zero, map_div₀, map_one, map_zero,
      map_ofNat]
    ring
  · have hf' : aeval (fun l => genericTorusCoordinates t l / genericTorusCoordinates t (unitIndex a)) (identityEquation t a) =
        1 + P⁻¹ * P⁻¹ - P⁻¹ - P⁻¹ := by
      rw [hf, genericTorusCoordinates, restrict_coordinates_unit_index, div_self hP0]
      simp only [div_eq_mul_inv, one_mul]
      rfl
    rw [hf']
    refine exists_iterate_valuation_ge_one O hO _ _ 1 (3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hQ, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring
  · have hf' : aeval (fun l => genericTorusCoordinates t l / genericTorusCoordinates t (inverseIndex a)) (identityEquation t a) =
        P * P + 1 - P - P := by
      rw [hf, genericTorusCoordinates, restrict_coordinates_inverse_index, div_self (inv_ne_zero hP0)]
      simp only [div_inv_eq_mul, one_mul]
      rfl
    rw [hf']
    refine exists_iterate_valuation_ge_one O hO _ _ 1 (-3 / 2) (1 / 2) ?_
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, hP, Derivation.map_one_eq_zero,
      map_zero, map_div₀, map_one, map_ofNat]
    ring

theorem identity_equations_valuation_condition [NeZero t] : (forms2 ℚ t).HasValuationDerivativeWitness 0
    (genericTorusCoordinates t) (identityEquation t) := by
  intro O b hO _ _
  obtain ⟨a, hb⟩ : ∃ a, b = 0 ∨ b = unitIndex a ∨ b = inverseIndex a := by
    rcases index_cases b with h | ⟨a, h⟩ | ⟨a, h⟩
    exacts [⟨0, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩, ⟨a, Or.inr (Or.inr h)⟩]
  obtain ⟨n, hn⟩ := exists_generated_preimage O hO a hb
  exact ⟨a, List.replicate n (eulerDerivation t a), fun D hD a' =>
      (List.eq_of_mem_replicate hD) ▸ form_value_euler_mem_rat_range a a', hn⟩

end TorusSurfaceExample

open TorusSurfaceExample in
theorem exists_torus_surface_witness : ∃ ξ : Fin (2 + 2 + 1) → RationalFunctionField 2, (forms2 ℚ 2).IsGenericPoint2 0 ξ ∧
    (∀ a, (identityEquation 2 a).IsHomogeneous 1) ∧ (forms2 ℚ 2).BaseLocusCodimensionAtLeastTwo (RationalFunctionField 2)
        (identityEquation 2) ∧
    (forms2 ℚ 2).HasValuationDerivativeWitness 0 ξ (identityEquation 2) :=
  ⟨genericTorusCoordinates 2, generic_torus_is_generic_point 2, identity_equation_homogeneous,
      identity_equations_trdeg_drop_two, identity_equations_valuation_condition⟩

end ArithmeticResults.LogCotangent2
