/- Reading edition
Represents homogeneous polynomials by fixed-degree coefficient vectors and combines
evaluation, span and height estimates to obtain bounded coefficients for translated
equations.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures
public import P.Consequences.T.TranslatedPolynomialDefinition
public import P.Consequences.N.NumberFieldHeightExtensionFormula
public import P.Consequences.G.GaloisDescentHeightBound
public import P.Consequences.P.PullbackCoefficientHeightBound
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoefficientHeightReduction
open NumberField Height Module MvPolynomial

def DegreeExponent (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (DegreeExponent r d) := by unfold DegreeExponent; infer_instance

def DegreeExponent.toFinsupp3 {r d : ℕ} (e : DegreeExponent r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem card_degree_exponent_le (r d : ℕ) : Fintype.card (DegreeExponent r d) ≤ (d + 1) ^ (r + 1) := by
  unfold DegreeExponent
  exact (Fintype.card_subtype_le _).trans (by simp)

def homogeneousOfCoeffs {F : Type} [Field F] {r d : ℕ} (w : DegreeExponent r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.toFinsupp3 (w e)

section Approximation10
variable {F : Type} [Field F] {r d : ℕ}

theorem aeval_homogeneous_of_coeffs {E : Type} [Field E] [Algebra F E] (w : DegreeExponent r d → F) (x : Fin (r + 1) → E) :
    aeval x (homogeneousOfCoeffs w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [homogeneousOfCoeffs, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem DegreeExponent.degree_to_finsupp (e : DegreeExponent r d) : e.toFinsupp3.degree = d := by
  show ∑ i ∈ e.toFinsupp3.support, e.toFinsupp3 i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem DegreeExponent.to_finsupp_injective : Function.Injective (DegreeExponent.toFinsupp3 (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [DegreeExponent.toFinsupp3] using this

theorem is_homogeneous_of_coeffs (w : DegreeExponent r d → F) : (homogeneousOfCoeffs w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.degree_to_finsupp

theorem coeff_height_of_coeffs_le [NumberField F] (w : DegreeExponent r d → F) :
    ∑ α ∈ (homogeneousOfCoeffs w).support, logHeight₁ ((homogeneousOfCoeffs w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := DegreeExponent.to_finsupp_injective (r := r) (d := d)
  have hcoeff : ∀ e, (homogeneousOfCoeffs w).coeff e.toFinsupp3 = w e := by
    intro e
    simp only [homogeneousOfCoeffs, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ hOneLeE4 => if_neg (fun h => hOneLeE4 (hinj h))) (by simp)]
    simp
  have hsupp : (homogeneousOfCoeffs w).support ⊆ Finset.univ.image (DegreeExponent.toFinsupp3 (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [homogeneousOfCoeffs, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (homogeneousOfCoeffs w).support, logHeight₁ ((homogeneousOfCoeffs w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (DegreeExponent.toFinsupp3 (r := r) (d := d)),
          logHeight₁ ((homogeneousOfCoeffs w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end Approximation10


theorem homogeneous_component_eq_of_coeffs {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = homogeneousOfCoeffs fun e : DegreeExponent r d => p.coeff e.toFinsupp3 := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [homogeneousOfCoeffs, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : DegreeExponent r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.toFinsupp3 = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ hOneLeE4 => if_neg fun h =>
      hOneLeE4 (DegreeExponent.to_finsupp_injective (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.degree_to_finsupp

theorem homogeneous_component_map {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem vanish_iff_of_span_eq {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def homogeneousOfCoeffsLinear (K : Type) [Field K] (r d : ℕ) :
    (DegreeExponent r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.toFinsupp3).comp (LinearMap.proj e)

theorem homogeneous_of_coeffs_linear_apply {K : Type} [Field K] {r d : ℕ} (u : DegreeExponent r d → K) :
    homogeneousOfCoeffsLinear K r d u = homogeneousOfCoeffs u := by
  simp [homogeneousOfCoeffsLinear, homogeneousOfCoeffs]

theorem log_height_embedding_mul_finrank {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := log_height_algebra_map x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem exists_relations_with_coeff_height_bound {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (hBounded32 : ArithmeticCore.V.Vojta.Bounded2 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, Sized2 g θ (σ i))
    (hLawBounded : ∀ j l, ∃ q, ArithmeticCore.V.Vojta.Bounded2 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → DegreeExponent r d → F), s ≤ Fintype.card (DegreeExponent r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (translatePoly (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → DegreeExponent r d → K :=
    fun a e => (translatePoly (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.toFinsupp3
  have hWitness : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((translatePoly (σ i) (law j) y).coeff e.toFinsupp3) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.toFinsupp3) (map_translatePoly (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have hStable5 : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [hWitness, hWitness]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with hOneLeH3
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have hDAux4 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have hAction4 := logHeight_translatePoly_coeff_le hμ hBounded32 hθ (hσ i) (hLawBounded j) y b hb
      (fun e : DegreeExponent r d => e.toFinsupp3)
    have heq := log_height_embedding_mul_finrank τ
      (fun e : DegreeExponent r d => (translatePoly (σ i) (law j) y).coeff e.toFinsupp3)
    have hFun : v (τ, i, j) = fun e => τ ((translatePoly (σ i) (law j) y).coeff e.toFinsupp3) := funext (hWitness τ i j)
    rw [hFun, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left hAction4 (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, hSpan, hw⟩ := exists_rational_basis_bounded_height (F := F) (L := K) v hStable5 _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (DegreeExponent r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (homogeneousOfCoeffsLinear K r d)
    have hφ : ∀ u, φ u = aeval x (homogeneousOfCoeffs u) := fun u => by
      simp [φ, homogeneous_of_coeffs_linear_apply]
    have hVal2 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (translatePoly (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := map_translatePoly (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, homogeneous_component_map, aeval_map_algebraMap, homogeneous_component_eq_of_coeffs]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, aeval_homogeneous_of_coeffs]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [vanish_iff_of_span_eq φ hSpan]
    constructor
    · intro h f i j
      obtain ⟨τ, hRegular20⟩ := hτ f
      have := h (τ, i, j)
      rw [hVal2] at this
      simpa only [hRegular20] using this
    · rintro h ⟨τ, i, j⟩
      rw [hVal2]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have hQSpec5 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have hFinrankTower3 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [hQSpec5, hOneLeH3, hFinrankTower3]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) hDAux4

end ArithmeticResults.LogCotangent2.CoefficientHeightReduction
