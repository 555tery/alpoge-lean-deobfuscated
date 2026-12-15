/- Reading edition
Builds explicit Witt vectors with polynomial coordinates, controls their weighted degrees
through filtrations, and derives the reduction statement for exponent vectors with a
coordinate coprime to p.
-/

import P.ExplicitBounds.W.WittVectorAuxiliaryPolynomialSetup
import Q.AdditionalResults.T.TruncatedWittChartRepresentation
import P.ExplicitBounds.W.WeightedWittSubstitutionInvariance

noncomputable section

namespace ArithBounds.Construction6

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem map_wittMk {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (wittOfInitialCoeffs p x₀ y) = wittOfInitialCoeffs p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [wittOfInitialCoeffs]
  · simp only [WittVector.map_coeff, wittOfInitialCoeffs, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeff_eq_of_truncate_eq {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem truncate_wittMk_eq {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (wittOfInitialCoeffs p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [wittOfInitialCoeffs, h0]
  · simp [wittOfInitialCoeffs, show k < m by omega, hy]

variable (p)

private theorem exists_inverse_mod_prime_pow2 (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hPowPos10 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ hPowPos10.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def unitWittVar (i : Fin s) : WittVector p (MvPolynomial (WittVarIndex s m) L) :=
  wittOfInitialCoeffs p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def baseWittVar : WittVector p (MvPolynomial (WittVarIndex s m) L) :=
  wittOfInitialCoeffs p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def inverseWittSubstitutionCoord (i₀ : Fin s) (e' : ℕ) (residues : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (WittVarIndex s m) L :=
  if v.1 = i₀ then (baseWittVar p L * unitWittVar p L i₀ ^ e').coeff (v.2 + 1)
  else
    (unitWittVar p L v.1 * (unitWittVar p L i₀ ^ e') ^ (p ^ m - residues v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def doubledWeightFiltration2 (w : σ → ℕ) : Filtration2 (MvPolynomial σ R) where
  F r := weightBoundSubgroup w (2 * r)
  one := by
    rw [mul_zero]
    exact (weightedDegreeFiltration (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ weightBoundSubgroup w (2 * (x + y))
    rw [mul_add]
    exact (weightedDegreeFiltration (R := R) w).mul ha hb

private theorem doubledWeightFiltration_monotone (w : σ → ℕ) :
    Monotone (doubledWeightFiltration2 (R := R) w).F := fun _ _ h =>
  weighted_degree_filtration_monotone (R := R) w (by omega)

private theorem map_mem_weightAtMost {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ weightBoundSubgroup w x) : map g P ∈ weightBoundSubgroup w x :=
  (mem_tuple_weight_at_most w).2 fun b hb => (mem_tuple_weight_at_most w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem unitWittVar_weight_bound (i : Fin s) :
    WittFilteredShifted (doubledWeightFiltration2 (R := L) (wittVarWeight p (s := s) (m := m))) 0 m
      (unitWittVar p L i) := by
  rintro (_ | j) hj
  · simp only [unitWittVar, wittOfInitialCoeffs, WittVector.coeff_mk]
    exact (weightedDegreeFiltration (R := L) _).one
  · simp only [unitWittVar, wittOfInitialCoeffs, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine weighted_degree_filtration_monotone _ ?_ ((weightedDegreeFiltration _).mul
      (ArithBounds.pow_mem_filtration_mul (weightedDegreeFiltration _) (variable_mem_tuple_weight_at_most _
          (Sum.inr i)) _) (variable_mem_tuple_weight_at_most _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [wittVarWeight, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem baseWittVar_weight_bound :
    HasWittDegreeBound (weightedDegreeFiltration (R := L) (wittVarWeight p (s := s) (m := m))) 1 m (baseWittVar p L) := by
  rintro (_ | j) hj <;>
  · simp only [baseWittVar, wittOfInitialCoeffs, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact weighted_degree_filtration_monotone _ (le_of_eq (by simp [wittVarWeight])) (variable_mem_tuple_weight_at_most _ _)

private theorem chartEval_mem_weightAtMost [CharP (MvPolynomial (WittVarIndex s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (residues : Fin s → ℕ) (v : Fin s × Fin m) :
    inverseWittSubstitutionCoord p L i₀ e' residues v ∈
      weightBoundSubgroup (wittVarWeight p (s := s) (m := m)) (3 * chartLevelWeight p v : ℕ) := by
  have hmono := doubledWeightFiltration_monotone (R := L) (wittVarWeight p (s := s) (m := m))
  have hε := WittFilteredShifted.pow hmono (unitWittVar_weight_bound p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have hIndexNonneg : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold inverseWittSubstitutionCoord
  split_ifs
  · have hDoubleIndexBound : HasWittDegreeBound (weightedDegreeFiltration (R := L) (wittVarWeight p (s :=
      s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (unitWittVar p L i₀ ^ e') := fun j hj => by
      have h1 := WittFilteredShifted.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        WittFilteredShifted (doubledWeightFiltration2 (R := L) (wittVarWeight p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact weighted_degree_filtration_monotone _ (le_of_eq (by push_cast; ring)) h1
    refine weighted_degree_filtration_monotone _ ?_ (HasWittDegreeBound.mul
        (fun j hj => baseWittVar_weight_bound p L j (hj.trans hk)) hDoubleIndexBound
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [chartLevelWeight]
    push_cast
    nlinarith [mul_nonneg hIndexNonneg hq]
  · have h1 := WittFilteredShifted.mul hmono (unitWittVar_weight_bound p L v.1)
      (WittFilteredShifted.pow hmono hε (p ^ m - residues v.1)) ((v.2 : ℕ) + 1) hk
    refine weighted_degree_filtration_monotone _ ?_ h1
    simp only [chartLevelWeight]
    push_cast
    nlinarith [mul_nonneg hIndexNonneg hq]

end Weights

theorem coprime_exponent_reduction : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    CoprimeReductionFromLemmas p K := by
  intro p _ K _ _ hNormAux hHomog R _ _ s m W V q hqV hqW e i₀ N he hQAux
  have hDegeneration := WeightedMonomials.witt_substitution_preservation p K s m R e i₀ q
  have hWeightedDegeneration : WeightedDegeneration (chartLevelWeight p) W (wittMonomialSubstitution p R m e i₀ q) :=
      hDegeneration.1 W hqW
  have hCoeffMem3 : ∀ b, (wittMonomialSubstitution p R m e i₀ q).coeff b ∈ V := hDegeneration.2.1 V hqV
  have hMinDegeneration : WeightedDegeneration (wittBlockWeight p i₀) (min N W) (wittMonomialSubstitution p R m e i₀ q) := fun b hb => by
    refine le_min (hQAux b hb) (le_trans ?_ (hWeightedDegeneration b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold wittBlockWeight chartLevelWeight
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set residues : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', hExponentSpec⟩ := exists_inverse_mod_prime_pow2 p m he
  have : CharP (MvPolynomial (WittVarIndex s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (WittVarIndex s m) R :=
    fun v => map (algebraMap K R) (inverseWittSubstitutionCoord p K i₀ e' residues v) with hG
  refine ⟨∑ b ∈ (wittMonomialSubstitution p R m e i₀ q).support, C ((wittMonomialSubstitution p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : WittVarIndex s m) ^ (min N W - Finsupp.weight (wittBlockWeight p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hWeightedMonomial : C ((wittMonomialSubstitution p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : WittVarIndex s m) ^ (min N W - Finsupp.weight (wittBlockWeight p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((wittMonomialSubstitution p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (wittBlockWeight p i₀) b) *
            ∏ v ∈ b.support, inverseWittSubstitutionCoord p K i₀ e' residues v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [hWeightedMonomial, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hCoeffMem3 b)
  ·
    rw [← mem_iff_weighted_degeneration]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have hTripleWeight := monomial_subst_mem_weight_bound (fun v => 3 * chartLevelWeight p v) (wittVarWeight p) G
      (fun v => map_mem_weightAtMost _ _ (chartEval_mem_weightAtMost p K i₀ e' residues v)) b
    have hX := ArithBounds.pow_mem_filtration_mul (weightedDegreeFiltration (R := R) (wittVarWeight p))
      (variable_mem_tuple_weight_at_most (R := R) (wittVarWeight p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (wittBlockWeight p i₀) b)
    refine weighted_degree_filtration_monotone _ ?_ ((weightedDegreeFiltration _).mul ((weightedDegreeFiltration _).mul
      (constant_mem_tuple_weight_at_most _ ((wittMonomialSubstitution p R m e i₀ q).coeff b)) hX) hTripleWeight)
    have h2 := hWeightedDegeneration b hb
    have h3 : min N W - Finsupp.weight (wittBlockWeight p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * chartLevelWeight p v) b =
        3 * Finsupp.weight (chartLevelWeight p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show wittVarWeight p (Sum.inl (none, 0) : WittVarIndex s m) = 1 by simp [wittVarWeight]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have hScaledConstCoeff : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have hPowPos10 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, residues i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) hPowPos10
      have h2 := Int.emod_nonneg (e i) hPowPos10.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (WittVarIndex s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (wittCoordinateAssignment p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have hNConstCoeff : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, teichmuller_mul_coeff2, pow_zero, pow_one, hScaledConstCoeff]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittChartRepresentation.pow_coeff_zero2, hNConstCoeff, one_pow]
    have hTeichMulConstCoeff : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [teichmuller_mul_coeff2, pow_zero, pow_one, mul_comm, ha]
    have hLogValueBase : wittCoordinateAssignment p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [wittCoordinateAssignment]
    have hTruncateMapBase : WittVector.truncate (m + 1) (WittVector.map φ (baseWittVar p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [baseWittVar, map_wittMk]
      exact truncate_wittMk_eq _ _ u (by simp [hφ, wittCoordinateAssignment]) fun j => by
        simp [hφ, wittCoordinateAssignment]
    have hTruncateMapN : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (unitWittVar p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [unitWittVar, map_wittMk]
      refine truncate_wittMk_eq _ _ (n i) (by rw [hNConstCoeff, map_one]) fun j => ?_
      rw [hn, teichmuller_mul_coeff2]
      simp [hφ, wittCoordinateAssignment]
    have hPhiEval : ∀ v : Fin s × Fin m, φ (inverseWittSubstitutionCoord p K i₀ e' residues v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - residues v.1)).coeff (v.2 + 1) := fun v => by
      unfold inverseWittSubstitutionCoord
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_truncate_eq ?_ v.2.isLt
        simp only [map_mul, map_pow, hTruncateMapBase, hTruncateMapN]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (inverseWittSubstitutionCoord p K i₀ e' residues v)
      else φ (inverseWittSubstitutionCoord p K i₀ e' residues v) with hy
    have hScaledY : ∀ v, wittCoordinateAssignment p (m := m) u u' t (Sum.inl (none, 0)) ^ wittBlockWeight p i₀ v * y v =
        eval₂ f.toRingHom (wittCoordinateAssignment p u u' t) (G v) := fun v => by
      simp only [hG, hy, hLogValueBase, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, wittBlockWeight, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, wittBlockWeight, pow_zero, one_mul]
        rfl
    have hH := hHomog R A (Fin s × Fin m) (WittVarIndex s m) f.toRingHom (wittBlockWeight p i₀) (min N W)
      (wittMonomialSubstitution p R m e i₀ q) y G (wittCoordinateAssignment p u u' t) (Sum.inl (none, 0)) hMinDegeneration hScaledY
    rw [hLogValueBase] at hH
    have hRecoverEval : eval₂ f.toRingHom y (wittMonomialSubstitution p R m e i₀ q) = _ :=
      hDegeneration.2.2 A f.toRingHom y
    rw [← hH, hRecoverEval]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (wittOfInitialCoeffs p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine truncate_wittMk_eq _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hTeichMulConstCoeff, hε0, one_mul]
      · simp only [hy, hPhiEval, ↓reduceIte, mul_assoc, teichmuller_mul_coeff2]
    have hTruncateOther : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (wittOfInitialCoeffs p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - residues i')) := fun i' hi' => by
      refine truncate_wittMk_eq _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, hNConstCoeff, WittChartRepresentation.pow_coeff_zero2, hε0, one_pow, one_mul]
      · simp only [hy, hPhiEval, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((wittOfInitialCoeffs p 1 fun j' => y (i₀, j')) ^ residues i *
          (if i = i₀ then 1 else wittOfInitialCoeffs p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ residues i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, WittChartRepresentation.truncate_pow_eq_pow_mod (hNConstCoeff i) (e' * residues i), hExponentSpec,
          ← WittChartRepresentation.truncate_pow_eq_pow_mod (hNConstCoeff i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, hTruncateOther i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ residues i *
              (n i * (n i₀ ^ e') ^ (p ^ m - residues i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ residues i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), truncate_pow_p_pow_eq_one hε0, mul_one]
    have hN := hNormAux A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [teichmuller_mul_coeff2, WittVector.mul_coeff_zero, teichmuller_mul_coeff2,
          WittChartRepresentation.pow_coeff_zero2, hTeichMulConstCoeff]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * hScaledConstCoeff i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [teichmuller_mul_coeff2, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ residues i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeff_eq_of_truncate_eq hT hk).symm

end ArithBounds.Construction6
