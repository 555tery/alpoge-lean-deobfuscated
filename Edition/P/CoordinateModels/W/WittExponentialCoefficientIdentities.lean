/- Reading edition
Defines exponential-type polynomials over Witt families, with constant term one and
multiplicative under addition, and proves that their coefficient spans multiply
additively, that coefficients raise to p-th powers predictably, and related derivative
identities.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditions
import P.CoordinateModels.E.ExponentialEvaluationAtSingleCoordinates
import P.CoordinateModels.R.RegularRepresentationOnPolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure IsWittExponential {A : Type} [CommRing A] (T : CoordPolynomial A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : CoordinateFamily p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def coeffSpan (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : CoordPolynomial A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : CoordPolynomial A dep}

theorem IsWittExponential.deriv_eq_C_coeff_mul (h : IsWittExponential p T) (I : WittMultiIndex dep) : D p A I T = C (T.coeff I) * T := by
  exact Reduction12.D_eq_C_mul_of_exponential (h.add _) I

theorem IsWittExponential.mul_mem2 (K : Type) [CommRing K] [Algebra K A] (h : IsWittExponential p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coeffSpan p K T w) (hy : y ∈ coeffSpan p K T w') : x * y ∈ coeffSpan p K T (w + w') := by
  refine Reduction12.mul_mem_of_span_mul ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := Reduction12.coeff_D_eq_sum (p := p) I J T (Finset.Subset.refl _)
  rw [h.deriv_eq_C_coeff_mul, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact Reduction12.structConst_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem IsWittExponential.coeff_single_pow_p_eq_next (hp : (p : A) = 0) (h : IsWittExponential p T) (l :
    ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := Reduction12.ev_singleWittPoint_coeff_mul_p h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (Reduction12.ev_singleWittPoint_X_pow (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (Reduction12.restrictToVar_coeff ⟨(l, i + 1), hi⟩ T s))

theorem IsWittExponential.coeff_last_slot_pow_p_eq_zero (hp : (p : A) = 0) (h : IsWittExponential p T) (v :
    CoordIndex dep) (hWitness : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← Reduction12.ev_singleWittPoint_coeff_mul_p h.zero (h.add _), hWitness, Reduction12.ev_singleWittPoint_top,
      Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

theorem IsWittRepresentation.commute_of_cross_cancellation (h : IsWittRepresentation p K t) (I J :
    WittMultiIndex dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, Reduction12.mul_eq_sum_proj_mul h, Reduction12.mul_eq_sum_proj_mul h]
  exact Finset.sum_congr rfl fun L _ => by rw [Reduction12.structConst_comm]

theorem IsWittRepresentation.mul_mem2 (h : IsWittRepresentation p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w',
    S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ gradedPiece p K t S) (hy : y ∈ gradedPiece p K t S') : x * y ∈ gradedPiece p K t S'' := by
  refine Reduction12.mul_mem_of_span_mul ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, hIndexJ, rfl⟩
  rw [Reduction12.mul_eq_sum_proj_mul h]
  exact Reduction12.structConst_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI hIndexJ, rfl⟩

theorem IsWittRepresentation.exists_universal_realization (h : IsWittRepresentation p K t) : ∃ (A : Type) (_ :
    CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : CoordPolynomial A dep), Function.Injective f ∧ IsWittExponential p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : CoordinateFamily p ι K, f (ev A dep (CoordinateFamily.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.commute_of_cross_cancellation I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := Reduction12.nonempty_lift_int t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => Reduction12.exponential_of_D_eq fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [Reduction12.coeff_D_eq_sum I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, Reduction12.mul_eq_sum_proj_mul h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [Reduction12.ev_eq_sum_monomials _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Reduction12.ev_map_monomial, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem exists_truncated_operator_family (N : ℝ) : ∃ t : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N),
    IsWittRepresentation p K t ∧
    (∀ I Q, (t I Q : CoordPolynomial K dep) = D p K I Q) ∧ ∀ (y : CoordinateFamily p ι K) Q, (val t y Q :
        CoordPolynomial K dep) = translateWitt dep K y Q := by
  exact ⟨Reduction12.reg2 p dep K N, Reduction12.reg_isRepresentation N, Reduction12.reg_apply, Reduction12.val_reg_apply⟩

theorem deriv_single_pow_p_eq_next [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : CoordIndex dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : CoordIndex dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := Reduction12.exists_truncatedSpace_mem (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (Reduction12.reg_isRepresentation (p := p) (dep := dep) (K := K) N).exists_universal_realization
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hMapEq := congrArg f (hT.coeff_single_pow_p_eq_next hp l i s hi)
  rw [map_pow, hf, hf] at hMapEq
  exact (Reduction12.reg_pow_apply _ p ⟨Q, hN⟩).symm.trans (by rw [hMapEq, Reduction12.reg_apply])

theorem deriv_pow_mem_span_scaled (I : WittMultiIndex dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : WittMultiIndex dep, slotDegree p J = k • slotDegree p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [slotDegree], by rw [pow_zero, D_zero]⟩
  | succ k ih =>
    rw [pow_succ]
    refine Reduction12.mul_mem_of_span_mul (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, hIndexJ, rfl⟩ _ rfl
    rw [diff_mul_diff_eq_sum]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hIndexJ]
    simpa using hL

end AuxiliaryTheory.CoordinateModels.WittPolynomials
