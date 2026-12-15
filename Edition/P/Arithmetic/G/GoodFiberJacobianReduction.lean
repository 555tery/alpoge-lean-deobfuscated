/- Reading edition
Uses derivations and a nonvanishing Jacobian expression to establish transcendence of
specialized ratios and exclude finitely many exceptional fibers.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace GoodFiberReduction

def exists_large_threshold (g f : BivariateRatPolynomial) : BivariateRatPolynomial := partialX g * derivative f - derivative g * partialX f

def fiberWronskian (f A₀ A₁ : BivariateRatPolynomial) : BivariateRatPolynomial := A₀ * exists_large_threshold A₁ f - A₁ * exists_large_threshold A₀ f

abbrev coefficientEmbedding : ℚ[X] →+* E := (algebraMap BivariateRatPolynomial E).comp C

theorem coeff_partial_x (G : BivariateRatPolynomial) (n : ℕ) : (partialX G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [partialX, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem partialX_C2 (c : ℚ[X]) : partialX (C c) = C (derivative c) := by
  ext1 n
  rw [coeff_partial_x, coeff_C, coeff_C]
  split_ifs <;> simp

theorem int_derivation_ratCast_eq_zero {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def intDerivationToRat {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, int_derivation_ratCast_eq_zero, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem exists_int_derivation_of_rat {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem derivation_algebraic_eq_zero {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (intDerivationToRat δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem transcendental_ratio_of_wronskian_ne_zero {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : BivariateRatPolynomial) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : BivariateRatPolynomial, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (partialX g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (fiberWronskian f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := derivation_algebraic_eq_zero δ halg
  have hfd : aevalAeval x ρ (partialX f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, int_derivation_ratCast_eq_zero]
  have hAux : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases hWitness : aevalAeval x ρ A₀ = 0
    · simp [hWitness]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero hWitness))
  rw [hchain A₁, hchain A₀] at hAux
  apply hW
  simp only [fiberWronskian, exists_large_threshold, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * hAux -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem aeval_mapped_C_X {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap BivariateRatPolynomial E).comp (C.comp C))) q).symm

theorem aeval_aeval_eq_aeval_map {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : BivariateRatPolynomial) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map coefficientEmbedding) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, aeval_mapped_C_X]
    rfl

theorem deriv_aeval_aeval_chain_rule {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : BivariateRatPolynomial) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (partialX g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map coefficientEmbedding) = (partialX g).map coefficientEmbedding := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, coeff_partial_x]
    exact hD _
  rw [aeval_aeval_eq_aeval_map, aeval_aeval_eq_aeval_map, aeval_aeval_eq_aeval_map, Differential.deriv_aeval_eq, hm, derivative_map]

theorem wronskian_ne_zero_of_independent (f : BivariateRatPolynomial) (A : Fin 2 → BivariateRatPolynomial) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (hKey : ∀ g, D (ι g) * ι (derivative f) = ι (partialX g * derivative f - derivative g * partialX f))
    (hAuxiliary2 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : fiberWronskian f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := hKey (A 0)
    have h2 := hKey (A 1)
    simp only [fiberWronskian, exists_large_threshold, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap BivariateRatPolynomial E (A 0) * h2 - algebraMap BivariateRatPolynomial E (A 1) * h1 + h
  have hWitness := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hWitness, mul_zero]
  have hk := (hAuxiliary2 _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem finite_fibers_sharing_irreducible_factor (f Q : BivariateRatPolynomial) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map coefficientEmbedding ∧
      p ∣ Q.map coefficientEmbedding}.Finite := by
  classical
  have hinj : Function.Injective coefficientEmbedding := (IsFractionRing.injective BivariateRatPolynomial E).comp C_injective
  have hQ' : Q.map coefficientEmbedding ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map coefficientEmbedding)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map coefficientEmbedding}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : coefficientEmbedding (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (coefficientEmbedding (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem aevalAeval_modByMonic_of_root {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : BivariateRatPolynomial)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end GoodFiberReduction

open GoodFiberReduction in
theorem good_fiber_reduction : GoodFiberReduction := by
  intro hRefinement hInputAux4 _ hBaseSpec4 f A hm hd hc hA hAConditions
  obtain ⟨D, -, hKey, hAuxiliary2⟩ := hRefinement f hd hc
  have hW := wronskian_ne_zero_of_independent f A hd hA D hKey hAuxiliary2
  refine ((hInputAux4 f).union ((hBaseSpec4 f (A 0) hm hd (hAConditions 0)).union ((hBaseSpec4 f (A 1) hm hd (hAConditions 1)).union
    (finite_fibers_sharing_irreducible_factor f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map coefficientEmbedding).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, hpPow, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨hpPow⟩
  obtain ⟨δ, hδ⟩ := exists_int_derivation_of_rat D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).mpr hy
    have h := hKey (C c)
    rw [partialX_C2, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have hRoot5 : ∀ g : BivariateRatPolynomial, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map coefficientEmbedding) := fun g => by rw [aeval_aeval_eq_aeval_map, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [hRoot5, AdjoinRoot.mk_eq_zero]
    exact hpd
  have hfa2 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, hfa2, ?_⟩
  rw [aevalAeval_modByMonic_of_root _ _ _ _ hg0, aevalAeval_modByMonic_of_root _ _ _ _ hg0]
  refine transcendental_ratio_of_wronskian_ne_zero Differential.deriv _ _ f (A 0) (A 1) a hfa2 (deriv_aeval_aeval_chain_rule hD _) ?_
  rw [hRoot5, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end ArithmeticCore.Deduction2.RationalValues2
