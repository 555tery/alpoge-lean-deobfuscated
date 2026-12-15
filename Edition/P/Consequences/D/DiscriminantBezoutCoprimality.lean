/- Reading edition
Combines a Bézout relation for separable polynomials over the fraction field with
Gauss-lemma facts to give U·F + V·F′ = D with leading coefficient times D coprime to F.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial

private theorem fin_succ_equiv_rename_succ2 {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

private theorem fin_succ_equiv_map_int_cast {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.finSuccEquiv ℚ n (F.map (Int.castRingHom ℚ)) =
      (MvPolynomial.finSuccEquiv ℤ n F).map (MvPolynomial.map (Int.castRingHom ℚ)) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply, Polynomial.map_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | mul_X p j hp =>
    cases j using Fin.cases with
    | zero => simp [hp, Polynomial.map_mul, MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [hp, Polynomial.map_mul, MvPolynomial.finSuccEquiv_X_succ]

private theorem squarefree_map_fraction_ring {R L : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field L] [Algebra R L] [IsFractionRing R L] {H : R[X]}
    (hprim : H.IsPrimitive) (hsq : Squarefree H) : Squarefree (H.map (algebraMap R L)) := by
  classical
  let : NormalizedGCDMonoid R := Classical.choice inferInstance
  have hinj := IsFractionRing.injective R L
  intro h hh
  have hHNonneg : H.map (algebraMap R L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 hprim.ne_zero
  have h0 : h ≠ 0 := by
    rintro rfl
    exact hHNonneg (by simpa using hh)
  obtain ⟨b, hb3, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
  set g := IsLocalization.integerNormalization (nonZeroDivisors R) h
  have hg0 : g ≠ 0 := fun hg =>
    h0 ((IsLocalization.integerNormalization_eq_zero_iff le_rfl h).1 hg)
  have hc : g.content ≠ 0 := (Polynomial.content_eq_zero_iff).not.2 hg0
  have hu1 : IsUnit (Polynomial.C (algebraMap R L g.content)) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2 hc))
  have hu2 : IsUnit (Polynomial.C (algebraMap R L b)) :=
    Polynomial.isUnit_C.2 (IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2
      (nonZeroDivisors.ne_zero hb3)))
  have hph : g.primPart.map (algebraMap R L) * Polynomial.C (algebraMap R L g.content) =
      Polynomial.C (algebraMap R L b) * h := by
    rw [mul_comm, ← Polynomial.map_C, ← Polynomial.map_mul, ← g.eq_C_content_mul_primPart, hb,
      Algebra.smul_def, Polynomial.algebraMap_apply]
  have hRes2 : Associated (g.primPart.map (algebraMap R L)) h := by
    refine (associated_mul_unit_right _ _ hu1).trans ?_
    rw [hph]
    exact associated_unit_mul_left _ _ hu2
  have hp := g.isPrimitive_primPart
  have hpp : g.primPart.map (algebraMap R L) * g.primPart.map (algebraMap R L) ∣
      H.map (algebraMap R L) :=
    (hRes2.mul_mul hRes2).dvd_iff_dvd_left.2 hh
  obtain ⟨Q, hQ⟩ := hp.dvd_of_fraction_map_dvd_fraction_map (K := L)
    (dvd_trans (dvd_mul_right _ _) hpp)
  have hpQ : g.primPart ∣ Q := by
    apply hp.dvd_of_fraction_map_dvd_fraction_map (K := L)
    rw [hQ, Polynomial.map_mul] at hpp
    exact (mul_dvd_mul_iff_left ((Polynomial.map_ne_zero_iff hinj).2 hp.ne_zero)).1 hpp
  have hunit : IsUnit g.primPart := hsq _ (hQ ▸ mul_dvd_mul_left _ hpQ)
  exact hRes2.isUnit (hunit.map (Polynomial.mapRingHom (algebraMap R L)))

private theorem separable_fraction_ring_of_injective_map {A B K L : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] (φ : A →+* B) (hφ : Function.Injective φ) (G : A[X])
    (h : ((G.map φ).map (algebraMap B L)).Separable) : (G.map (algebraMap A K)).Separable := by
  have hg : Function.Injective ((algebraMap B L).comp φ) :=
    (IsFractionRing.injective B L).comp hφ
  have hψ : (IsFractionRing.lift (K := K) hg).comp (algebraMap A K) = (algebraMap B L).comp φ :=
    RingHom.ext (IsFractionRing.lift_algebraMap hg)
  apply (Polynomial.separable_map (IsFractionRing.lift (K := K) hg)).1
  rwa [Polynomial.map_map, hψ, ← Polynomial.map_map]

private theorem separable_fin_succ_equiv_fraction_ring {n : ℕ} (F₁ : MvPolynomial (Fin (n + 1)) ℤ)
    (hsq : Squarefree (F₁.map (Int.castRingHom ℚ)))
    (hprim : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) :
    ((MvPolynomial.finSuccEquiv ℤ n F₁).map (algebraMap (MvPolynomial (Fin n) ℤ)
      (FractionRing (MvPolynomial (Fin n) ℤ)))).Separable := by
  have hFinSuccSquarefree : Squarefree (MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))) :=
    fun x hx => by
      have hx' := map_dvd (MvPolynomial.finSuccEquiv ℚ n).symm hx
      rw [map_mul, AlgEquiv.symm_apply_apply] at hx'
      simpa using (hsq _ hx').map (MvPolynomial.finSuccEquiv ℚ n)
  have hFinSuccPrimitive : (MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))).IsPrimitive :=
    fun r hr => by
      apply hprim
      have := map_dvd (MvPolynomial.finSuccEquiv ℚ n).symm hr
      rwa [← fin_succ_equiv_rename_succ2 r, AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply] at this
  have : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) _)
  have hSep : ((MvPolynomial.finSuccEquiv ℚ n (F₁.map (Int.castRingHom ℚ))).map
      (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))).Separable :=
    PerfectField.separable_iff_squarefree.2 (squarefree_map_fraction_ring hFinSuccPrimitive hFinSuccSquarefree)
  rw [fin_succ_equiv_map_int_cast] at hSep
  exact separable_fraction_ring_of_injective_map _
    (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int) _ hSep

private theorem coprime_rename_succ_of_primitive {n : ℕ} (F₁ : MvPolynomial (Fin (n + 1)) ℤ)
    (c : MvPolynomial (Fin n) ℤ) (hc : c ≠ 0)
    (hprim : ∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) :
    IsCoprimeOverRat ![MvPolynomial.rename Fin.succ c, F₁] := by
  intro q hq
  have h0 := hq 0
  have h1 := hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [MvPolynomial.map_rename] at h0
  have hc' : c.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    apply hc
    apply MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    rw [h, map_zero]
  obtain ⟨r, hr⟩ : MvPolynomial.finSuccEquiv ℚ n q ∣
      Polynomial.C (c.map (Int.castRingHom ℚ)) := by
    simpa [fin_succ_equiv_rename_succ2] using map_dvd (MvPolynomial.finSuccEquiv ℚ n) h0
  have hNonzero : MvPolynomial.finSuccEquiv ℚ n q * r ≠ 0 := by
    rw [← hr]
    exact Polynomial.C_ne_zero.2 hc'
  have hdeg : (MvPolynomial.finSuccEquiv ℚ n q).natDegree = 0 := by
    have := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (left_ne_zero_of_mul hNonzero)
      (right_ne_zero_of_mul hNonzero)] at this
    omega
  have hq' : q = MvPolynomial.rename Fin.succ ((MvPolynomial.finSuccEquiv ℚ n q).coeff 0) := by
    apply (MvPolynomial.finSuccEquiv ℚ n).injective
    rw [fin_succ_equiv_rename_succ2, ← Polynomial.eq_C_of_natDegree_eq_zero hdeg]
  rw [hq'] at h1 ⊢
  exact (hprim _ h1).map _

theorem exists_discriminant_bezout_coprime : BezoutImpliesDiscriminantCoprime := by
  intro hB n F₁ hsq hprim
  obtain ⟨U, V, D, hD, hUV⟩ :=
    hB _ (FractionRing (MvPolynomial (Fin n) ℤ)) _ (separable_fin_succ_equiv_fraction_ring F₁ hsq hprim)
  refine ⟨U, V, D, hD, hUV, coprime_rename_succ_of_primitive F₁ _ ?_ hprim⟩
  have hF : F₁ ≠ 0 := by
    rintro rfl
    exact hsq.ne_zero (map_zero _)
  have hG : MvPolynomial.finSuccEquiv ℤ n F₁ ≠ 0 := by
    simpa using hF
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hG) hD

end ArithmeticResults
