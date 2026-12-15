/- Reading edition
Controls logarithmic derivatives on a two-generator field and constructs normalized
derivations that express logarithmic Jacobians in coordinates adapted to a valuation.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace ValuationFrameReduction

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem rat_cast_mem_of_grid_boundary (hb : HasTranscendentalResidue2 O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem mem_of_grid_boundary (hb : HasTranscendentalResidue2 O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem inv_mem_of_valuation_eq_one2 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem valuation_mul_lt_one_of_mem {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def integralDerivSubalgebra (hb : HasTranscendentalResidue2 O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using rat_cast_mem_of_grid_boundary O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem aeval_aeval_mem_subalgebra2 (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem aeval_aeval_eq_zero_or_pow_mul_unit (ha : O.valuation a < 1) (hb : HasTranscendentalResidue2 O b) (D : Derivation ℚ M M) (hEvalNe : D a ∈ O)
    (hDBound6 : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have haMemO : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ integralDerivSubalgebra O hb D :=
    aeval_aeval_mem_subalgebra2 _ (show a ∈ integralDerivSubalgebra O hb D from ⟨haMemO, hEvalNe⟩)
      (show b ∈ integralDerivSubalgebra O hb D from ⟨mem_of_grid_boundary O hb, hDBound6⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using valuation_mul_lt_one_of_mem ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, hEst, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, hEst, by rw [map_mul, h]; simp; ring⟩

theorem logDeriv_pow_mul (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have hPowBound8 : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, hPowBound8, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem div_mem_and_val (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : HasTranscendentalResidue2 O b) (D : Derivation ℚ M M)
    (hEvalNe : D a / a ∈ O) (hDBound6 : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have haMemO : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hDeriv16 : D a ∈ O := by simpa [ha0] using mul_mem hEvalNe haMemO
  have hPolyBound4 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases aeval_aeval_eq_zero_or_pow_mul_unit ha hb D hDeriv16 hDBound6 P with h | ⟨t, u, hu, hEst, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, logDeriv_pow_mul D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) hEvalNe) (mul_mem hEst (inv_mem_of_valuation_eq_one2 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (hPolyBound4 r hr).resolve_left hr0
  have h2 := (hPolyBound4 s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem deriv_eq_zero_on_adjoin_pair (D : Derivation ℚ M M) (hEvalNe : D a = 0) (hDBound6 : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have hPolyBound4 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [hEvalNe, hDBound6]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, hPolyBound4 r hr, hPolyBound4 s hs]
  simp

theorem derivation_eq_zero_of_algebraic_generators (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (hEvalNe : D a = 0) (hDBound6 : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [deriv_eq_zero_on_adjoin_pair D hEvalNe hDBound6 _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem binary_values_input_ne_zero (P : TwoVariableDifferentialCoordinates M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.jacobian4 a b ≠ 0 := by
  intro hIndexJ
  unfold TwoVariableDifferentialCoordinates.jacobian4 at hIndexJ
  obtain ⟨h1x, hNonnegAux3, hXSqBound, hTwo2⟩ := P.dual
  have hE := derivation_eq_zero_of_algebraic_generators halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination hIndexJ)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [hNonnegAux3, hTwo2] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, hXSqBound] using hE P.x
  have hF := derivation_eq_zero_of_algebraic_generators halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have hA7 : P.D₁ a = 0 := by simpa [hNonnegAux3, hTwo2] using hF P.y
  have h := derivation_eq_zero_of_algebraic_generators halg P.D₁ hA7 hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def logCoordinateDerivation (P : TwoVariableDifferentialCoordinates M) (a b : M) : Derivation ℚ M M :=
  (a / P.jacobian4 a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def normalizedTransverseDerivation (P : TwoVariableDifferentialCoordinates M) (a b : M) : Derivation ℚ M M :=
  (P.jacobian4 a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem logCoordinateDerivation_apply (P : TwoVariableDifferentialCoordinates M) (w : M) :
    logCoordinateDerivation P a b w = a / P.jacobian4 a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [logCoordinateDerivation]

theorem scaled_bound_derivative_apply (P : TwoVariableDifferentialCoordinates M) (w : M) :
    normalizedTransverseDerivation P a b w = (P.jacobian4 a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [normalizedTransverseDerivation]

theorem logJacobian_change_of_coordinates (P : TwoVariableDifferentialCoordinates M) (ha : a ≠ 0) (hIndexJ : P.jacobian4 a b ≠ 0) (s t : M) :
    P.jacobian4 s t / (s * t) = P.jacobian4 a b / a * (logCoordinateDerivation P a b s / s * (normalizedTransverseDerivation P a b t / t) -
      normalizedTransverseDerivation P a b s / s * (logCoordinateDerivation P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [logCoordinateDerivation_apply, logCoordinateDerivation_apply, scaled_bound_derivative_apply, scaled_bound_derivative_apply]
  unfold TwoVariableDifferentialCoordinates.jacobian4 at hIndexJ ⊢
  field_simp
  ring

end Jacobian

theorem isAlgebraic_over_mapped_pair {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hMapEq12 : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← hMapEq12]
  obtain ⟨p, hp0, hAux3⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hAux3
  convert hAux3 using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end ValuationFrameReduction

open ValuationFrameReduction in
theorem matAct : ValuationFrameReduction := by
  intro hLog hLift2 hGroundAll K _ _ P O hfin hDivEq2
  obtain ⟨hO, z, hz⟩ := hDivEq2
  obtain ⟨π, hPiNeZero, hPiValue, hPiSpec9, halg⟩ := hGroundAll K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := hLift2 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have hVanish : HasTranscendentalResidue2 O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have hPiValLtOne : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 hPiValue
  have hMapPiNeZero : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 hPiNeZero
  have hAlg3 := isAlgebraic_over_mapped_pair halg
  have hJac : ∀ u v, P'.jacobian4 (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.jacobian4 u v) := by
    intro u v
    simp only [TwoVariableDifferentialCoordinates.jacobian4, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := binary_values_input_ne_zero P' hAlg3
  have hIndexJ : P.jacobian4 π z ≠ 0 := fun h => hJ' (by rw [hJac, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 hPiValue.le, z, mem_of_grid_boundary O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, logCoordinateDerivation P' a b g / g ∈ O' := by
    refine div_mem_and_val hPiValLtOne hMapPiNeZero hVanish _ ?_ ?_
    · rw [logCoordinateDerivation_apply, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.jacobian4 a b by
        unfold TwoVariableDifferentialCoordinates.jacobian4; ring, div_mul_cancel₀ _ hJ', div_self hMapPiNeZero]
      exact one_mem O'
    · rw [logCoordinateDerivation_apply, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, normalizedTransverseDerivation P' a b g / g ∈ O' := by
    refine div_mem_and_val hPiValLtOne hMapPiNeZero hVanish _ ?_ ?_
    · rw [scaled_bound_derivative_apply, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [scaled_bound_derivative_apply, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.jacobian4 a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, logCoordinateDerivation P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (rat_cast_mem_of_grid_boundary O' hVanish) hA s (hAlg3 s)
  have h2 : ∀ s, normalizedTransverseDerivation P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (rat_cast_mem_of_grid_boundary O' hVanish) hB s (hAlg3 s)
  set m := ∑ i, c i * (logCoordinateDerivation P' a b (u i) / u i * (normalizedTransverseDerivation P' a b (v i) / v i) -
    normalizedTransverseDerivation P' a b (u i) / u i * (logCoordinateDerivation P' a b (v i) / v i)) with hm
  have hPhiAux5 : algebraMap K _ φ = P'.jacobian4 a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [logJacobian_change_of_coordinates P' hMapPiNeZero hJ']
    ring
  have hMapEq : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    valuation_mul_lt_one_of_mem (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.jacobian4 π z) = m := by
    rw [map_div₀, map_mul, ← hJac, ← ha, ← hb, hPhiAux5]
    field_simp
  have hUpper : O.valuation (φ * π / P.jacobian4 π z) < 1 := (hlt _).1 (hm' ▸ hMapEq)
  have hc' := hPiSpec9 _ hUpper
  refine ⟨φ / P.jacobian4 π z, ?_, (div_mul_cancel₀ φ hIndexJ).symm⟩
  rwa [show φ * π / P.jacobian4 π z / π = φ / P.jacobian4 π z by field_simp] at hc'

end ArithmeticCore.Deduction2.RationalValues2
