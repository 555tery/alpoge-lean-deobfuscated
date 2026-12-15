/- Reading edition
Defines three sector matrices with explicit inverses and isolates a parameter variable as
a polynomial variable over a fraction field, deriving lower bounds on its exponent in
supports of evaluated derivatives from divisibility.
-/

module
public import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces
public import P.CoordinateModels.P.PerturbedEvaluationDivisibility

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def sectorMatrix (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def eventual_base_mem (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem sectorMatrix_mul_inverse (A : Type) [CommRing A] (v : Fin 3) : sectorMatrix A v * eventual_base_mem A v = 1 := by
  fin_cases v
  · simp [sectorMatrix, eventual_base_mem]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sectorMatrix, eventual_base_mem]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sectorMatrix, eventual_base_mem]

theorem action_sectorMatrix {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittAuxiliary.act2 (sectorMatrix (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [sectorMatrix, WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem map_localJet_eq_action {S : Type} [CommRing S] [Algebra K S] (φ : CoordPolynomial K (constantDepth 3 (m +
    1)) →+* S) (v : Fin 3) (e : ℕ) :
    CoordinateFamily.map φ (localJetTuple p K m v e) = WittAuxiliary.act2 (sectorMatrix (WittVector p K) v)
      ![CoordinateFamily.map φ (wittVariables p _ K) 1 ^ e * CoordinateFamily.map φ (wittVariables p _ K) 2,
          CoordinateFamily.map φ (wittVariables p _ K) 0] := by
  rw [action_sectorMatrix]
  funext i
  fin_cases v <;> fin_cases i <;> simp [localJetTuple, sig, CoordinateFamily.map]

variable (K m) in
def sector_and_auxiliary_inputs : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] (CoordPolynomial K (constantDepth 3 (m + 1)))[X] :=
  aeval fun v => if v = parameterCoord m then Polynomial.X else Polynomial.C (X v)

theorem eval_parameterSplit (Q : CoordPolynomial K (constantDepth 3 (m + 1))) : (sector_and_auxiliary_inputs K m Q).eval
    (X (parameterCoord m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [sector_and_auxiliary_inputs]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, sector_and_auxiliary_inputs, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem le_exponent_of_X_pow_dvd {Q : CoordPolynomial K (constantDepth 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣
    sector_and_auxiliary_inputs K m Q)
    {a : WittMultiIndex (constantDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (parameterCoord m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (parameterCoord m) ^ M * R.eval (X (parameterCoord m)) := by
    rw [← eval_parameterSplit Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (parameterCoord m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev Orthogonal2 : Type := FractionRing (CoordPolynomial K (constantDepth 3 (m + 1)))

variable (K m) in
def parameterSplitFrac : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] (Orthogonal2 K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (CoordPolynomial K (constantDepth 3 (m + 1)))
      (Orthogonal2 K m))).comp (sector_and_auxiliary_inputs K m)

theorem parameterSplitFrac_eq_map (Q : CoordPolynomial K (constantDepth 3 (m + 1))) : parameterSplitFrac K m Q =
    (sector_and_auxiliary_inputs K m Q).map (algebraMap _ (Orthogonal2 K m)) := rfl

theorem le_exponent_of_X_pow_dvd_frac {Q : CoordPolynomial K (constantDepth 3 (m + 1))} {M : ℕ} (h :
    Polynomial.X ^ M ∣ parameterSplitFrac K m Q)
    {a : WittMultiIndex (constantDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (parameterCoord m) := by
  refine le_exponent_of_X_pow_dvd ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (Orthogonal2 K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem wittVariables_coeff_zero_map {S : Type} [CommRing S] (φ : CoordPolynomial K (constantDepth 3 (m + 1)) →+* S) (l : Fin 3) :
    (CoordinateFamily.map φ (wittVariables p (constantDepth 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [CoordinateFamily.map, WittVector.map_coeff, wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem parameterSplitFrac_X : parameterSplitFrac K m (X (parameterCoord m)) = Polynomial.X := by
  rw [parameterSplitFrac_eq_map, sector_and_auxiliary_inputs, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem parameterSplitFrac_eval_zero_ne {v : CoordIndex (constantDepth 3 (m + 1))} (hWitness : v ≠ parameterCoord m) :
    (parameterSplitFrac K m (X v)).eval 0 ≠ 0 := by
  rw [parameterSplitFrac_eq_map, sector_and_auxiliary_inputs, aeval_X, ite_eq_right hWitness, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem vanishing_order_le_exponent [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : CoordPolynomial K (constantDepth 2 (m + 1))}
    (hP : WittAuxiliary.AuxVar (sectorMatrix (WittVector p K)) m μ₁ μ₂ T (rename (fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : WittMultiIndex (constantDepth 2 (m + 1))) {a : WittMultiIndex (constantDepth 3 (m + 1))}
    (ha : a ∈ (ev K _ (localJetTuple p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (parameterCoord m) := by
  have : Infinite (Orthogonal2 K m) := Infinite.of_injective _ (algebraMap K (Orthogonal2 K m)).injective
  refine le_exponent_of_X_pow_dvd_frac ?_ ha
  have hNe : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex (constantDepth 3 (m + 1))) ≠ parameterCoord m :=
    fun l hl h => hl (congrArg (fun w : CoordIndex (constantDepth 3 (m + 1)) => w.1.1) h)
  rw [ev_map_eq, map_localJet_eq_action]
  refine X_pow_dvd_ev_deriv hP v (sectorMatrix_mul_inverse _ v) he ?_ ?_ ?_ I
  · rw [wittVariables_coeff_zero_map]; exact parameterSplitFrac_X
  · rw [wittVariables_coeff_zero_map]; exact parameterSplitFrac_eval_zero_ne (hNe 2 (by decide))
  · rw [wittVariables_coeff_zero_map]; exact parameterSplitFrac_eval_zero_ne (hNe 0 (by decide))

theorem indexWeight_constantDepth {d : ℕ} (I : WittMultiIndex (constantDepth d (m + 1))) : indexWeight p 1 I =
    (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, wt, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem indexWeight_indicator_single {d : ℕ} (i : Fin d) (a : WittMultiIndex (constantDepth d (m + 1))) :
    indexWeight p (indicatorWeight2 {i}) a =
      (Finsupp.weight (WittAuxiliary.copyWeight p i) (a.mapDomain fun v : CoordIndex (constantDepth d (m + 1)) =>
          v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [indicatorWeight2, WittAuxiliary.copyWeight, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [indicatorWeight2, WittAuxiliary.copyWeight, h]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
