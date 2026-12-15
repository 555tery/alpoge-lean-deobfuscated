/- Reading edition
Develops homogenization and dehomogenization and proves that a homogeneous polynomial
vanishes at normalized coordinates in the quotient fraction field exactly when the
defining polynomial divides it.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts.HypersurfaceModel
open MvPolynomial

theorem eval2_homogeneous_scale_right {R S σ : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a : σ → S) (t : S) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    eval₂ f (fun i => a i * t) p = t ^ d * eval₂ f a p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i ∈ m.support, m i = d := by
    have h := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem cons_snoc_middle_eq {n : ℕ} {S : Type*} (h : Fin (n + 2) → S) :
    (Fin.cons (h 0) (Fin.snoc (fun j : Fin n => h j.succ.castSucc) (h (Fin.last _)) : Fin (n + 1) → S) :
      Fin (n + 2) → S) = h := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.cons_succ, Fin.snoc_last, Fin.succ_last]
    · rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_castSucc]

variable {K : Type} [Field K] {n : ℕ}

def mid (j : Fin n) : Fin (n + 2) := j.succ.castSucc

theorem mid_ne_last (j : Fin n) : mid j ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne

def homogenizeMiddle (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin (n + 2)) K :=
  ∑ m ∈ p.support, C (p.coeff m) * X 0 ^ (p.totalDegree - m.degree) * rename mid (monomial m 1)

theorem is_homogeneous_homogenize_middle (p : MvPolynomial (Fin n) K) : (homogenizeMiddle p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hle : m.degree ≤ p.totalDegree := le_totalDegree hm
  have h := ((isHomogeneous_C (Fin (n + 2)) (p.coeff m)).mul
    (isHomogeneous_X_pow (0 : Fin (n + 2)) (p.totalDegree - m.degree))).mul
    ((isHomogeneous_monomial (d := m) (1 : K) rfl).rename_isHomogeneous (f := mid))
  convert h using 1
  omega

theorem eval2_homogenization {S : Type*} [CommSemiring S] (f : K →+* S) (a : Fin (n + 2) → S) (ha : a 0 = 1)
    (p : MvPolynomial (Fin n) K) : eval₂ f a (homogenizeMiddle p) = eval₂ f (a ∘ mid) p := by
  conv_rhs => rw [p.as_sum]
  simp only [homogenizeMiddle, eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, ha, one_pow, mul_one, eval₂_rename,
    eval₂_monomial, map_one, one_mul]

def dehomogenizingCoords : Fin (n + 2) → MvPolynomial (Fin n) K := Fin.cons 1 (Fin.snoc X 0)

theorem aeval_dehomogenizing_coords_homogenize (p : MvPolynomial (Fin n) K) : aeval (dehomogenizingCoords (K := K)) (homogenizeMiddle p) = p := by
  have hm : dehomogenizingCoords (K := K) (n := n) ∘ mid = (X : Fin n → MvPolynomial (Fin n) K) := funext fun j => by
    simp [dehomogenizingCoords, mid]
  rw [aeval_def, eval2_homogenization _ _ rfl, hm, algebraMap_eq, eval₂_eta]

theorem last_not_mem_homogenization_vars (p : MvPolynomial (Fin n) K) : Fin.last (n + 1) ∉ (homogenizeMiddle p).vars := by
  intro h
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h)
  rcases Finset.mem_union.1 (vars_mul _ _ hm) with h3 | h3
  · rcases Finset.mem_union.1 (vars_mul _ _ h3) with h4 | h4
    · simp [vars_C] at h4
    · have h5 := vars_pow _ _ h4
      rw [vars_X] at h5
      exact absurd (Finset.mem_singleton.1 h5) (by simp [Fin.ext_iff])
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (vars_rename _ _ h3)
    exact mid_ne_last j hj

theorem eq_zero_of_dvd_and_last_absent {F Q : MvPolynomial (Fin (n + 2)) K} (hl : pderiv (Fin.last _) F ≠ 0)
    (hQ : Fin.last (n + 1) ∉ Q.vars) (h : F ∣ Q) : Q = 0 := by
  obtain ⟨H, rfl⟩ := h
  by_contra hQNonneg
  have hF0 : F ≠ 0 := left_ne_zero_of_mul hQNonneg
  have hHNeZero6 : H ≠ 0 := right_ne_zero_of_mul hQNonneg
  have hF : Fin.last _ ∈ F.vars := by
    by_contra h
    exact hl (pderiv_eq_zero_of_notMem_vars h)
  obtain ⟨m, hm, hi⟩ := (mem_vars _).1 hF
  have h1 := degreeOf_mul_eq (n := Fin.last (n + 1)) hF0 hHNeZero6
  have h2 : degreeOf (Fin.last (n + 1)) (F * H) ≤ 0 := degreeOf_le_iff.2 fun m' hm' => by
    by_contra h'
    exact hQ ((mem_vars _).2 ⟨m', hm', Finsupp.mem_support_iff.2 (by omega)⟩)
  have h3 := monomial_le_degreeOf (Fin.last (n + 1)) hm
  have h4 : m (Fin.last (n + 1)) ≠ 0 := Finsupp.mem_support_iff.1 hi
  omega

variable (K n) in
def lastVariableSubstitution : Fin (n + 2) → Polynomial (MvPolynomial (Fin n) K) :=
  Fin.cons 1 (Fin.snoc (fun j => Polynomial.C (X j)) Polynomial.X)

theorem eval2_last_variable_substitution {S : Type*} [CommRing S] (g : MvPolynomial (Fin n) K →+* S) (t : S)
    (p : MvPolynomial (Fin (n + 2)) K) :
    Polynomial.eval₂ g t (aeval (lastVariableSubstitution K n) p) =
      eval₂ (g.comp C) (Fin.cons 1 (Fin.snoc (fun j => g (X j)) t) : Fin (n + 2) → S) p := by
  rw [aeval_def, ← Polynomial.coe_eval₂RingHom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun c => by simp
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [lastVariableSubstitution]
    · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [lastVariableSubstitution]

theorem dehomogenized_polynomial_ne_zero {N : ℕ} {F : MvPolynomial (Fin (n + 2)) K} (hF : F.IsHomogeneous N)
    (hF0 : F ≠ 0) : aeval (lastVariableSubstitution K n) F ≠ 0 := by
  intro h
  let ι' : K →+* FractionRing (MvPolynomial (Fin (n + 2)) K) :=
    (algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))).comp C
  let a : Fin (n + 2) → FractionRing (MvPolynomial (Fin (n + 2)) K) := fun i =>
    algebraMap (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K)) (X i)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (n + 2)) K) (FractionRing (MvPolynomial (Fin (n + 2)) K))
  have ha0 : a 0 ≠ 0 := (map_ne_zero_iff _ hinj).2 (X_ne_zero 0)
  have h1 : eval₂ ι' a F ≠ 0 := by
    have hEvalMap : algebraMap _ (FractionRing (MvPolynomial (Fin (n + 2)) K)) (eval₂ C X F) = eval₂ ι' a F :=
      eval₂_comp_left _ _ _ _
    rw [← hEvalMap, eval₂_eta]
    exact (map_ne_zero_iff _ hinj).2 hF0
  have h2 := congrArg (Polynomial.eval₂ (eval₂Hom ι' (fun j => a (mid j) / a 0)) (a (Fin.last _) / a 0)) h
  rw [eval2_last_variable_substitution, Polynomial.eval₂_zero] at h2
  have h3 : (eval₂Hom ι' (fun j => a (mid j) / a 0)).comp C = ι' := RingHom.ext fun c => by simp
  have h4 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom ι' (fun j => a (mid j) / a 0) (X j))
      (a (Fin.last _) / a 0)) : Fin (n + 2) → _) = fun i => a i / a 0 := by
    conv_rhs => rw [← cons_snoc_middle_eq (fun i => a i / a 0)]
    simp [div_self ha0, mid]
  rw [h3, h4] at h2
  have h5 := eval2_homogeneous_scale_right ι' (fun i => a i / a 0) (a 0) hF
  simp only [div_mul_cancel₀ _ ha0] at h5
  rw [h2, mul_zero] at h5
  exact h1 h5

section FunctionField

variable (F : MvPolynomial (Fin (n + 2)) K)

abbrev HypersurfaceRing := MvPolynomial (Fin (n + 2)) K ⧸ Ideal.span {F}

variable [(Ideal.span {F}).IsPrime]

abbrev HypersurfaceFractionField := FractionRing (HypersurfaceRing F)

def scalarToFractionField : K →+* HypersurfaceFractionField F :=
  (algebraMap (HypersurfaceRing F) (HypersurfaceFractionField F)).comp ((Ideal.Quotient.mk _).comp C)

instance [CharZero K] : CharZero (HypersurfaceFractionField F) :=
  ⟨fun a b h => Nat.cast_injective (R := K) ((scalarToFractionField F).injective (by simpa using h))⟩

def weightLevelSet (i : Fin (n + 2)) : HypersurfaceFractionField F := algebraMap (HypersurfaceRing F) (HypersurfaceFractionField F) (Ideal.Quotient.mk _ (X i))

theorem eval2_eq_quotient_image (p : MvPolynomial (Fin (n + 2)) K) :
    eval₂ (scalarToFractionField F) (weightLevelSet F) p = algebraMap (HypersurfaceRing F) (HypersurfaceFractionField F) (Ideal.Quotient.mk _ p) := by
  have h : (eval₂Hom (scalarToFractionField F) (weightLevelSet F) : MvPolynomial (Fin (n + 2)) K →+* HypersurfaceFractionField F) =
      (algebraMap (HypersurfaceRing F) (HypersurfaceFractionField F)).comp (Ideal.Quotient.mk _) :=
    ringHom_ext (fun c => by simp [scalarToFractionField]) (fun i => by simp [weightLevelSet])
  exact RingHom.congr_fun h p

theorem quotient_image_eq_zero_iff_dvd (p : MvPolynomial (Fin (n + 2)) K) :
    algebraMap (HypersurfaceRing F) (HypersurfaceFractionField F) (Ideal.Quotient.mk _ p) = 0 ↔ F ∣ p := by
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem quotient_coord_ne_zero {N : ℕ} (hN : 2 ≤ N) (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (i : Fin (n + 2)) :
    weightLevelSet F i ≠ 0 := by
  intro h
  obtain ⟨H, hH⟩ := (quotient_image_eq_zero_iff_dvd F (X i)).1 h
  have hHNeZero6 : H ≠ 0 := by
    rintro rfl
    exact X_ne_zero (R := K) i (by simpa using hH)
  have h1 := congrArg totalDegree hH
  rw [totalDegree_X, totalDegree_mul_of_isDomain hF0 hHNeZero6, hF.totalDegree hF0] at h1
  omega

def coordinateRatio3 (i : Fin (n + 2)) : HypersurfaceFractionField F := weightLevelSet F i / weightLevelSet F 0

theorem eval_ratios_eq_zero_iff_dvd (hc0 : weightLevelSet F 0 ≠ 0) {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K}
    (hp : p.IsHomogeneous d) : eval₂ (scalarToFractionField F) (coordinateRatio3 F) p = 0 ↔ F ∣ p := by
  have h : coordinateRatio3 F = fun i => weightLevelSet F i * (weightLevelSet F 0)⁻¹ := funext fun i => div_eq_mul_inv _ _
  rw [h, eval2_homogeneous_scale_right _ _ _ hp, eval2_eq_quotient_image, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hc0)), quotient_image_eq_zero_iff_dvd]

end FunctionField

end ArithmeticCore.V.importedCharts.HypersurfaceModel
