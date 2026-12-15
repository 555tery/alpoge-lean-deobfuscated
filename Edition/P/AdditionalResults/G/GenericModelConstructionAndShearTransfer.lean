/- Reading edition
Constructs a generic model by lifting roots through integral closures of monic
leading-variable relations, bounds the field degree, and shows the generic model property
transfers along inverse shear coordinate changes.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace CyclicIsogenyBounds.E.PeriodLemmas

open MvPolynomial

theorem exists_hom_extension_of_integral {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem exists_root_lift_of_monic {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set qOmega := q.map (algebraMap (integralClosure R Ω) Ω) with hqAux13
  have hSplits : qOmega.Splits := IsAlgClosed.splits qOmega
  obtain ⟨u, hu⟩ := hq
  have hMonic23 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ qOmega.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, hMonic23, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let rootsLifted : Multiset (integralClosure R Ω) := qOmega.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : rootsLifted.map (algebraMap (integralClosure R Ω) Ω) = qOmega.roots := by
    simp only [rootsLifted, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val qOmega.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (rootsLifted.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = qOmega.leadingCoeff := by
      rw [hqAux13, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← hqAux13, hSplits.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have hEventually25 : (q.map ev).eval t = ev q.leadingCoeff * (rootsLifted.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [hEventually25] at ht
  have hNonzero : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have hProdZero : (rootsLifted.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left hNonzero
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hProdZero)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ qOmega.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [hqAux13, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section DualityCondition
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def wittVariables (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem eval_map_lineSubstitution {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((wittVariables j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (wittVariables j g m) = _
  unfold wittVariables
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem eval_lineSubstitution_eq_update (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (wittVariables j g m).eval t = aeval (Function.update g j t) m := by
  have h := eval_map_lineSubstitution j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem lineSubstitution_monomial_form (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem eq_single_of_large_exponent (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem exponent_le_totalDegree2 (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem coeff_wittVariables_top (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (wittVariables j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (wittVariables j g m).coeff k = 0 := by
  classical
  choose a ha using lineSubstitution_monomial_form j g (A := A)
  have hsum : wittVariables j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold wittVariables
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have hCoeffOne : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        hCoeffOne, zsmul_eq_mul, mul_one]
    · intro d hd hNonzero
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (eq_single_of_large_exponent j _ d h.le (le_totalDegree hd)) hNonzero
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := exponent_le_totalDegree2 j m d hd
    omega

end DualityCondition

section Integral

theorem aeval_congr_vars {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem map_aeval12 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem var_lt_of_ne_lead {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (hWitness : p.vars ⊆ CyclicIsogenyBounds.E.indicesLe j)
    (hi : i ∈ p.vars) (hNonzero : i ≠ j) : i.val < j.val := by
  have h := hWitness hi
  simp only [CyclicIsogenyBounds.E.indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => hNonzero (Fin.ext e))

theorem intCast_isUnit_of_rat_algebra {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem var_le_lead {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (hWitness : p.vars ⊆ CyclicIsogenyBounds.E.indicesLe j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := hWitness hi
  simp only [CyclicIsogenyBounds.E.indicesLe, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem lineSubstitution_monic_of_units {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : CyclicIsogenyBounds.E.IsLeadingNonconstant j m) :
    (wittVariables j g m).natDegree = m.totalDegree ∧ IsUnit (wittVariables j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨hLead4, hLeadingCoeff4⟩ := coeff_wittVariables_top j g m
  have hu := hunit _ hc
  have hDegree21 : (wittVariables j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hLeadingCoeff4) (hLead4 ▸ hu.ne_zero)
  refine ⟨hDegree21, ?_⟩
  rw [Polynomial.leadingCoeff, hDegree21, hLead4]
  exact hu

theorem lineSubstitution_monic_of_leading {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : CyclicIsogenyBounds.E.IsLeadingNonconstant j m) :
    (wittVariables j g m).natDegree = m.totalDegree ∧ IsUnit (wittVariables j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨hLead4, hLeadingCoeff4⟩ := coeff_wittVariables_top j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    intCast_isUnit_of_rat_algebra (Q := ℚ) _ hc
  have hDegree21 : (wittVariables j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hLeadingCoeff4) (hLead4 ▸ hu.ne_zero)
  refine ⟨hDegree21, ?_⟩
  rw [Polynomial.leadingCoeff, hDegree21, hLead4]
  exact hu

theorem isIntegral_of_unit_leading_root {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have hMonic23 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, hMonic23, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem isIntegral_over_baseSubalgebra {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → CyclicIsogenyBounds.E.IsLeadingNonconstant j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (CyclicIsogenyBounds.E.baseSubalgebra z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (CyclicIsogenyBounds.E.baseSubalgebra z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ CyclicIsogenyBounds.E.baseSubalgebra z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : CyclicIsogenyBounds.E.baseSubalgebra z η))
    · let A := integralClosure (CyclicIsogenyBounds.E.baseSubalgebra z η) ValuedField
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ ValuedField).2 (ih i' h')⟩ else 0
      have hLi := hL i (by omega)
      obtain ⟨-, hlc⟩ := lineSubstitution_monic_of_leading i g (m i) hLi
      have hEvalZero36 : ((wittVariables i g (m i)).map (algebraMap A ValuedField)).eval (η i) = 0 := by
        rw [eval_map_lineSubstitution, ← h0 i (by omega)]
        apply aeval_congr_vars
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ var_lt_of_ne_lead hLi.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := CyclicIsogenyBounds.E.baseSubalgebra z η) _ (isIntegral_of_unit_leading_root _ hlc _ hEvalZero36)

end Integral

section Degree

open IntermediateField in
theorem finrank_baseField_le {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → ValuedField) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → CyclicIsogenyBounds.E.IsLeadingNonconstant j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (CyclicIsogenyBounds.E.baseField5 z η) ValuedField ∧ Module.finrank (CyclicIsogenyBounds.E.baseField5 z η) ValuedField ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ ValuedField := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : CyclicIsogenyBounds.E.baseField5 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k hSizeBound18 hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have hExtendEq : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have hMonic34 := hL j hSizeBound18
    obtain ⟨hDegree21, hlc⟩ := lineSubstitution_monic_of_leading j g (m j) hMonic34
    have hEvalZero36 : ((wittVariables j g (m j)).map (algebraMap (F k) ValuedField)).eval (η j) = 0 := by
      rw [eval_map_lineSubstitution, ← h0 j hSizeBound18]
      apply aeval_congr_vars
      intro i' hi'
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := var_lt_of_ne_lead hMonic34.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := isIntegral_of_unit_leading_root _ hlc _ hEvalZero36
    have hpne : wittVariables j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, hExtendEq, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have hDegLe := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hEvalZero36)
    have := Polynomial.natDegree_le_natDegree hDegLe
    rw [hDegree21] at this
    exact this.trans (hD j hSizeBound18)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k hSizeBound18 ih =>
      intro hk2
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k hSizeBound18 (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k hSizeBound18) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases hZLe8 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 hZLe8 le_rfl
    have hFTop : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [hFTop, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have hETop : CyclicIsogenyBounds.E.baseField5 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, CyclicIsogenyBounds.E.lowerIndexSet, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [hETop]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ ValuedField) ValuedField = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem exists_integral_lift_of_roots {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (target6 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = target6 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → CyclicIsogenyBounds.E.IsLeadingNonconstant j (m j))
    (hVanish36 : ∀ j : Fin 10, z ≤ j.val → aeval target6 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = target6 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = target6 i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases hKLt2 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have hSizeBound18 : z ≤ k := by omega
      have hMonic34 := hL j hSizeBound18
      obtain ⟨-, hlc⟩ := lineSubstitution_monic_of_units  j η (m j) hunit hMonic34
      have ht : ((wittVariables j η (m j)).map ev).eval (target6 j) = 0 := by
        rw [eval_map_lineSubstitution, ← hVanish36    j hSizeBound18]
        apply aeval_congr_vars
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := var_lt_of_ne_lead hMonic34.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, hEventually25⟩ := exists_root_lift_of_monic ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have hNonzero : i ≠ j := fun e => hKLt2 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne hNonzero]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact hEventually25
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← eval_lineSubstitution_eq_update];      exact hr
        · have hjPrimeLt : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [aeval_congr_vars             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := var_le_lead     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz hjPrimeLt

end Construction

section Preliminaries9

theorem adjoin_range_subtype_eq_top {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem generic_model_exists : CyclicIsogenyBounds.E.GenericModelExists := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, hDegCond, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let polyRing := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing polyRing)
  let closureF := AlgebraicClosure F
  let S := integralClosure polyRing Ω
  have hInjAlg : Function.Injective (algebraMap polyRing Ω) := by
    rw [IsScalarTower.algebraMap_eq polyRing (FractionRing polyRing) Ω]
    exact (algebraMap (FractionRing polyRing) Ω).injective.comp (IsFractionRing.injective polyRing (FractionRing polyRing))
  have hinj : Function.Injective (algebraMap polyRing S) := fun a b h => hInjAlg (congrArg Subtype.val h)
  let evalHom : polyRing →+* closureF := (MvPolynomial.aeval (fun i : σ => algebraMap F closureF (ξ i.1))).toRingHom
  obtain ⟨ev, hEventually25⟩ := exists_hom_extension_of_integral hinj evalHom
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap polyRing S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (intCast_isUnit_of_rat_algebra (Q := ℚ) (A := polyRing) c hc).map (algebraMap polyRing S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F closureF (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, hEventually25, evalHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have hVanish36 : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F closureF (ξ i)) (m j) = 0 := by
    intro j hj
    have h := map_aeval12 (algebraMap F closureF) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, hEtaIntegral, hEtaEval, hEtaRel⟩ := exists_integral_lift_of_roots ev hunit z base _ hbase m (fun j hj => (hDegCond j hj).1) hVanish36
  let etaOmega : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range etaOmega)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨etaOmega i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [map_aeval12, map_zero]
    have h2 := map_aeval12 (algebraMap S Ω) η (m j)
    rw [hEtaRel j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := adjoin_range_subtype_eq_top etaOmega
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap polyRing Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', etaOmega, hEtaIntegral i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' hInjAlg
  obtain ⟨hfin, hrank⟩ := finrank_baseField_le z δ (by omega) η' m htop (fun j hj => (hDegCond j hj).1)
    (fun j hj => (hDegCond j hj).2.1) hm'
  refine ⟨htop, hind, isIntegral_over_baseSubalgebra z η' m (fun j hj => (hDegCond j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap polyRing S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', etaOmega]
  have h2 : ev.comp ψ = (algebraMap F closureF).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F closureF).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, hEtaEval]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F closureF).injective (by rw [← this, map_zero])

end Preliminaries9

section AuxiliaryResults4

variable {ValuedField : Type*} [Field ValuedField] [CharZero ValuedField]

omit [CharZero ValuedField] in
theorem aeval_inverseShear (η : Fin 10 → ValuedField) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i) = if i < j then η i - (c i : ValuedField) * η j else η i := by
  unfold CyclicIsogenyBounds.E.shearInverse2
  split_ifs <;> simp

omit [CharZero ValuedField] in
theorem aeval_shear_inverseShear (η : Fin 10 → ValuedField) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c k)) (CyclicIsogenyBounds.E.shearMap j c i) = η i := by
  unfold CyclicIsogenyBounds.E.shearMap
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, aeval_inverseShear, if_pos h, lt_irrefl, if_false]
    simp
  · simp [aeval_inverseShear, h]

theorem baseSubalgebra_inverseShear_eq (z : ℕ) (η : Fin 10 → ValuedField) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    CyclicIsogenyBounds.E.baseSubalgebra z (fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i)) = CyclicIsogenyBounds.E.baseSubalgebra z η := by
  have hjm : η j ∈ CyclicIsogenyBounds.E.baseSubalgebra z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [CyclicIsogenyBounds.E.baseSubalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hMapAux4 : η i ∈ CyclicIsogenyBounds.E.baseSubalgebra z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [aeval_inverseShear]
    split_ifs
    · exact sub_mem hMapAux4 (mul_mem (natCast_mem _ _) hjm)
    · exact hMapAux4
  · rw [CyclicIsogenyBounds.E.baseSubalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ CyclicIsogenyBounds.E.baseSubalgebra z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : ValuedField) * η' j else η' i := by
      simp only [η', aeval_inverseShear, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ CyclicIsogenyBounds.E.baseSubalgebra z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem baseField_inverseShear_eq (z : ℕ) (η : Fin 10 → ValuedField) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    CyclicIsogenyBounds.E.baseField5 z (fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i)) = CyclicIsogenyBounds.E.baseField5 z η := by
  have hjm : η j ∈ CyclicIsogenyBounds.E.baseField5 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [CyclicIsogenyBounds.E.baseField5, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hMapAux4 : η i ∈ CyclicIsogenyBounds.E.baseField5 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [aeval_inverseShear]
    split_ifs
    · exact sub_mem hMapAux4 (mul_mem (natCast_mem _ _) hjm)
    · exact hMapAux4
  · rw [CyclicIsogenyBounds.E.baseField5, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ CyclicIsogenyBounds.E.baseField5 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : ValuedField) * η' j else η' i := by
      simp only [η', aeval_inverseShear, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ CyclicIsogenyBounds.E.baseField5 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def rationalInverseShear (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem aeval_rationalInverseShear {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (rationalInverseShear j c i) = aeval ξ (CyclicIsogenyBounds.E.shearInverse2 j c i) := by
  rw [aeval_inverseShear]
  unfold rationalInverseShear
  split_ifs <;> simp

end AuxiliaryResults4

section GenericModelShearTransfer

theorem generic_model_shear_transfer (F : Type) [Field F] [CharZero F] (ValuedField : Type) [Field ValuedField] [CharZero ValuedField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → ValuedField)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : CyclicIsogenyBounds.E.IsGenericModel z δ ξ m η) :
    CyclicIsogenyBounds.E.IsGenericModel z δ (fun i => aeval ξ (CyclicIsogenyBounds.E.shearInverse2 j c i)) (fun i => bind₁ (CyclicIsogenyBounds.E.shearMap j c) (m i))
      (fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → ValuedField := fun i => aeval η (CyclicIsogenyBounds.E.shearInverse2 j c i) with hHalf
  have hEvalEta : ∀ i, aeval (fun k => η' k) (CyclicIsogenyBounds.E.shearMap j c i) = η i :=
    aeval_shear_inverseShear η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hEvalEta i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold CyclicIsogenyBounds.E.shearMap
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let pivot : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X pivot else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X pivot else X i
    have hBindInv : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, pivot, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun hBindInv p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', aeval_inverseShear]
      split_ifs <;> simp [pivot]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [baseSubalgebra_inverseShear_eq z η j c hj]
    simp only [η', aeval_inverseShear]
    split_ifs
    · have hc : IsIntegral (CyclicIsogenyBounds.E.baseSubalgebra z η) ((c i : ℕ) : ValuedField) := by
        have := isIntegral_algebraMap (R := CyclicIsogenyBounds.E.baseSubalgebra z η) (A := ValuedField) (x := ((c i : ℕ) : CyclicIsogenyBounds.E.baseSubalgebra z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (CyclicIsogenyBounds.E.shearMap j c k)) = η := funext hEvalEta
    rw [this]; exact hm i hi
  · rw [baseField_inverseShear_eq z η j c hj]; exact hfin
  · rw [baseField_inverseShear_eq z η j c hj]; exact hrank
  · intro G hGMem
    have e1 : aeval η' G = aeval η (bind₁ (rationalInverseShear j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_rationalInverseShear η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (CyclicIsogenyBounds.E.shearInverse2 j c i)) G = aeval ξ (bind₁ (rationalInverseShear j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_rationalInverseShear ξ j c i).symm)
    rw [e2]; rw [e1] at hGMem; exact hspec _ hGMem

end GenericModelShearTransfer

end CyclicIsogenyBounds.E.PeriodLemmas

namespace CyclicIsogenyBounds.E

theorem generic_model_exists_holds : CyclicIsogenyBounds.E.GenericModelExists := CyclicIsogenyBounds.E.PeriodLemmas.generic_model_exists

theorem generic_shear_transfer_holds : CyclicIsogenyBounds.E.GenericModelShearTransfer := by
  intro F _ _ ValuedField _ _ z δ ξ m η j c hj hG
  exact CyclicIsogenyBounds.E.PeriodLemmas.generic_model_shear_transfer F ValuedField z δ ξ m η j c hj hG

end CyclicIsogenyBounds.E
