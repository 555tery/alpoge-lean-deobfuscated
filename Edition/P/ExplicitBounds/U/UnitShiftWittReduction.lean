/- Reading edition
Constructs a homogenized substitution polynomial from twisted Witt vectors, verifies its
weight bounds and coefficient membership, and proves the reduction statement for arbitrary
exponents with unit shift.
-/

import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup
import P.ExplicitBounds.W.WeightedWittSubstitutionInvariance

noncomputable section

namespace ArithBounds.Construction6

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials

section AuxSection2

variable (p : ℕ) [Fact p.Prime]

private abbrev RelVarIndex (s m : ℕ) := Option (Fin s) × Fin m

private def relVarWeight {s m : ℕ} (v : RelVarIndex s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def relVarPowWeight {s m : ℕ} (v : RelVarIndex s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def twistedWitt {A : Type} [CommRing A] {s m : ℕ} (y : RelVarIndex s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  wittOfInitialCoeffs p 1 (fun j => y (none, j)) ^ n * wittOfInitialCoeffs p 1 (fun j => y (some i, j))

private def twistedWittCoeff (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (RelVarIndex s m) R :=
  (twistedWitt p (X : RelVarIndex s m → MvPolynomial (RelVarIndex s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def relVarSubst (R : Type) [CommRing R] {s m : ℕ} :
    RelVarIndex s m → MvPolynomial (WittVarIndex s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def relVarEval {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : RelVarIndex s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def homogenizedReduction (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : WittChartPoly R s m) : MvPolynomial (WittVarIndex s m) R :=
  ∑ b ∈ (aeval (twistedWittCoeff p R e) q).support, C ((aeval (twistedWittCoeff p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (relVarPowWeight p) b) *
      ∏ v ∈ b.support, relVarSubst p R v ^ b v

omit [Fact p.Prime] in
private theorem wittMk_coeff_zero {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (wittOfInitialCoeffs p x₀ y).coeff 0 = x₀ := by
  simp [wittOfInitialCoeffs]

omit [Fact p.Prime] in
private theorem wittMk_coeff_succ {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (wittOfInitialCoeffs p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [wittOfInitialCoeffs, h]

private theorem witt_pow_coeff_zero {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem map_twistedWitt {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : RelVarIndex s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (twistedWitt p y n i) = twistedWitt p (fun v => g (y v)) n i := by
  simp [twistedWitt, WeightedMonomials.map_witt_of_finite_coords]

omit [Fact p.Prime] in
private theorem witt_filtered_shifted_of_option {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    WittFilteredShifted (weightedDegreeFiltration (R := R) (relVarWeight p (s := s) (m := m))) 0 m
      (wittOfInitialCoeffs p (A := MvPolynomial (RelVarIndex s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [wittOfInitialCoeffs] using (weightedDegreeFiltration (R := R) (relVarWeight p (s := s) (m := m))).one
  · simp only [wittOfInitialCoeffs, WittVector.coeff_mk]
    split_ifs with h
    · refine weighted_degree_filtration_monotone _ (le_of_eq ?_) (variable_mem_tuple_weight_at_most (R := R) (relVarWeight p) (c, ⟨j,
        h⟩))
      simp only [relVarWeight]
      push_cast
      ring
    · exact zero_mem _

private theorem twistedWittCoeff_mem_weight {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (RelVarIndex s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    twistedWittCoeff p R e v ∈ weightBoundSubgroup (relVarWeight p) (chartLevelWeight p v : ℤ) := by
  have hm := weighted_degree_filtration_monotone (R := R) (relVarWeight p (s := s) (m := m))
  have h : WittFilteredShifted (weightedDegreeFiltration (R := R) (relVarWeight p (s := s) (m := m))) 0 m
      (twistedWitt p (X : RelVarIndex s m → MvPolynomial (RelVarIndex s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [twistedWitt, add_zero] using
      WittFilteredShifted.mul hm (WittFilteredShifted.pow hm (witt_filtered_shifted_of_option p none) _)
          (witt_filtered_shifted_of_option p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [chartLevelWeight]
  push_cast
  ring

private theorem aeval_twisted_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : WittChartPoly R s m)
    (hq : WeightedDegeneration (chartLevelWeight p) W q) : WeightedDegeneration (relVarWeight p) W (aeval
        (twistedWittCoeff p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (RelVarIndex s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (RelVarIndex s m) R)).injective p
    rw [← mem_iff_weighted_degeneration] at hq ⊢
    exact aeval_mem_weight_bound2 _ _ _ (fun v => twistedWittCoeff_mem_weight p e v) hq

omit [Fact p.Prime] in
private theorem powWeight_le_relWeight {s m : ℕ} (b : RelVarIndex s m →₀ ℕ) :
    Finsupp.weight (relVarPowWeight p) b ≤ Finsupp.weight (relVarWeight p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, relVarPowWeight, relVarWeight]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem coeff_mem_of_mem_map {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem aeval_twisted_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : WittChartPoly R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : RelVarIndex s m →₀ ℕ) :
    (aeval (twistedWittCoeff p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      twistedWittCoeff p R e v ∈ (MvPolynomial.map (σ := RelVarIndex s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨twistedWittCoeff p K e v, by
      rw [twistedWittCoeff, twistedWittCoeff, ← WittVector.map_coeff, map_twistedWitt]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact coeff_mem_of_mem_map V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem relVarSubst_mem_weight {R : Type} [CommRing R] {s m : ℕ} (v : RelVarIndex s m) :
    relVarSubst p R v ∈ weightBoundSubgroup (wittVarWeight p) ((2 * relVarPowWeight p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine weighted_degree_filtration_monotone _ (Nat.cast_le.2 ?_)
      (variable_mem_tuple_weight_at_most (R := R) (wittVarWeight p) (Sum.inl (none, j.succ)))
    simp only [wittVarWeight, relVarPowWeight, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (weightedDegreeFiltration (R := R) (wittVarWeight p (s := s) (m := m))).mul
      (ArithBounds.pow_mem_filtration_mul (weightedDegreeFiltration (R := R) (wittVarWeight p (s := s) (m := m)))
        (variable_mem_tuple_weight_at_most (R := R) (wittVarWeight p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (variable_mem_tuple_weight_at_most (R := R) (wittVarWeight p) (Sum.inl (some i, j.succ)))
    refine weighted_degree_filtration_monotone _ (le_of_eq ?_) h
    simp only [wittVarWeight, relVarPowWeight, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem homogenizedReduction_weight_bound (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : WittChartPoly R s m)
    (hq : WeightedDegeneration (chartLevelWeight p) W q) : WeightedDegeneration (wittVarWeight p) (2 * W)
        (homogenizedReduction p R W e q) := by
  classical
  rw [← mem_iff_weighted_degeneration]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (relVarPowWeight p) b ≤ W :=
    (powWeight_le_relWeight p b).trans (aeval_twisted_weight_bound p K e q hq b hb)
  have hG := monomial_subst_mem_weight_bound (fun v => 2 * relVarPowWeight p v) (wittVarWeight p) (relVarSubst p R)
    (relVarSubst_mem_weight p) b
  rw [Finsupp.prod] at hG
  have h := (weightedDegreeFiltration (wittVarWeight p)).mul ((weightedDegreeFiltration (wittVarWeight p)).mul
    (constant_mem_tuple_weight_at_most (wittVarWeight p) ((aeval (twistedWittCoeff p R e) q).coeff b))
    (ArithBounds.pow_mem_filtration_mul (weightedDegreeFiltration (wittVarWeight p))
      (variable_mem_tuple_weight_at_most (R := R) (wittVarWeight p) (Sum.inl (none, 0) : WittVarIndex s m))
      (W - Finsupp.weight (relVarPowWeight p) b))) hG
  refine weighted_degree_filtration_monotone (wittVarWeight p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * relVarPowWeight p v) b =
      2 * Finsupp.weight (relVarPowWeight p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : wittVarWeight p (Sum.inl (none, 0) : WittVarIndex s m) = 1 := by simp [wittVarWeight]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have hWeightLe : (Finsupp.weight (relVarPowWeight p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem homogenizedReduction_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : WittChartPoly R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : WittVarIndex s m →₀ ℕ) : (homogenizedReduction p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : WittVarIndex s m, (X v : MvPolynomial (WittVarIndex s m) R) ∈
      (MvPolynomial.map (σ := WittVarIndex s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : RelVarIndex s m,
      relVarSubst p R v ∈ (MvPolynomial.map (σ := WittVarIndex s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [homogenizedReduction, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_mem_of_mem_map V (aeval_twisted_coeff_mem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem eval_aeval_twistedWittCoeff {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : WittChartPoly R s m) (f : R →+* A) (y : RelVarIndex s m → A) :
    eval₂ f y (aeval (twistedWittCoeff p R e) q) = eval₂ f (fun v =>
      (twistedWitt p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (RelVarIndex s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (twistedWittCoeff p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, twistedWittCoeff]
  rw [← WittVector.map_coeff, map_twistedWitt]
  simp

private theorem unit_inverse_identity {A : Type} [CommRing A] {x₀ x' u₀ unitPart a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * unitPart = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * unitPart) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem truncate_wittMk_eq_teichmuller_mul {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (wittOfInitialCoeffs p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [WittAuxiliary.truncate_eq_iff_coeff]
  intro j hj
  rw [WittAuxiliary.teichmuller_mul_coeff2]
  rcases j with _ | j
  · rw [wittMk_coeff_zero, pow_zero, pow_one, hc]
  · rw [wittMk_coeff_succ p _ _ (by omega : j < m), hy]

private theorem twistedWitt_coeff_eval {A : Type} [CommRing A] [CharP A p]
    (hChar4 : TeichmullerNormalization p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (twistedWitt p (relVarEval p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have hTruncEq : WittVector.truncate (m + 1)
      (twistedWitt p (relVarEval p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [twistedWitt, map_mul, map_pow,
      truncate_wittMk_eq_teichmuller_mul p u a (fun j => relVarEval p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      truncate_wittMk_eq_teichmuller_mul p (u' i) (t i * a)
        (fun j => relVarEval p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_pow_coeff_zero, witt_pow_coeff_zero] at h
  rw [WittAuxiliary.truncate_eq_iff_coeff.1 hTruncEq n hn, ← unit_inverse_identity (hx i) ha (ht i) h0,
    ← hChar4 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, WittAuxiliary.teichmuller_mul_coeff2]

omit [Fact p.Prime] in
private theorem wittVarEval_relation {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : RelVarIndex s m) :
    wittCoordinateAssignment p (m := m) u u' t (Sum.inl (none, 0)) ^ relVarPowWeight p v *
        relVarEval p u u' a (fun i => t i * a) v =
      eval₂ f (wittCoordinateAssignment p u u' t) (relVarSubst p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [relVarSubst, relVarEval, relVarPowWeight, eval₂_X, wittCoordinateAssignment, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [relVarSubst, relVarEval, relVarPowWeight, eval₂_mul, eval₂_pow, eval₂_X, wittCoordinateAssignment,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end AuxSection2

theorem unit_shift_reduction : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    UnitReductionFromLemmas p K := by
  intro p _ K _ _ hChar4 hpAux R _ _ s m W V q hV hW e
  refine ⟨homogenizedReduction p R W e q, homogenizedReduction_coeff_mem p e q V hV, homogenizedReduction_weight_bound p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := hpAux R A (RelVarIndex s m) (WittVarIndex s m) f.toRingHom (relVarPowWeight p) W
    (aeval (twistedWittCoeff p R e) q) (relVarEval p u u' a fun i => t i * a) (relVarSubst p R)
    (wittCoordinateAssignment p u u' t) (Sum.inl (none, 0))
    (fun b hb => (powWeight_le_relWeight p b).trans (aeval_twisted_weight_bound p K e q hW b hb))
    (wittVarEval_relation p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [eval_aeval_twistedWittCoeff]
  congr 2
  funext v
  rw [twistedWitt_coeff_eval p hChar4 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end ArithBounds.Construction6
